"""Candidate data for the compressed column test.

The move codes are untrusted suggestions. The kernel checks each
translation and orientation and recomputes all signed sums.
"""

import argparse
from collections import Counter
from pathlib import Path
from scripts.centre import (
    A,
    B,
    add,
    bits,
    canonical,
    data,
    ends,
    focus,
    make_centre,
    move,
    pack,
    splice,
    swap,
)

UNIT = 10**12
BASE = ((A, B),)


def tag(p):
    x, y = p
    assert -32 <= x < 32 and -32 <= y < 32
    return (x + 32) * 64 + y + 32


def stamp(w):
    r = 1
    for a, b in w:
        r = r * 16777216 + tag(a) * 4096 + tag(b)
    return (r * 2654435761) % 4294967291


def initial(C, s, sep=3):
    data = []
    near = []
    for j, L in enumerate(C):
        if j == 0:
            continue
        V = dict(L)
        p = canonical(BASE, s)
        if j <= sep and V.get(p, 0) > 0:
            near.append((j, V.pop(p)))
        if V:
            data.append((j, list(V.items()), 0))
    return near, data


def unique(w):
    return len(set(ends(w))) == len(w) * 2


def root(c, T, side, D):
    out = []
    for j, L, _ in T:
        V = Counter()
        r = B if side == 1 else A
        test = A if side == 1 else B
        for w, v in L:
            for u in [w, swap(w)]:
                for p in ends(u):
                    t = move(u, p, r, c)
                    if (test in ends(t)) != (side == 2):
                        continue
                    if unique(t):
                        V[pack(t)] += v
        V = sorted(
            [(w, v) for w, v in V.items() if v], key=lambda p: stamp(p[0]), reverse=True
        )
        out.append(measure(D, j, V))
    return out


def measure(D, j, T):
    fee = sum(abs(v) * 5 ** len(w) * UNIT // (D**j * 6 ** len(w)) + 1 for w, v in T)
    return j, T, fee


def form(D, m, V):
    X, Y, Z = V

    def tensorP(U, V):
        return [
            (
                r + s,
                [(w + u, x * y) for w, x in R for u, y in S] if r + s <= m else None,
                a * b // UNIT + 1,
            )
            for r, R, a in U
            for s, S, b in V
        ]

    def subP(U):
        return [(r, [(w, -v) for w, v in T] if r <= m else None, a) for r, T, a in U]

    def rotateP(U):
        return [
            (r, [(focus(w), v) for w, v in T] if r <= m else None, a) for r, T, a in U
        ]

    def tr(T):
        for w, v in T:
            if not unique(w):
                yield (), 0
            else:
                f, t = splice(w)
                yield t, v * f

    def trP(U):
        return [(r, list(tr(T)) if r <= m else None, 6 * a // 5 + 1) for r, T, a in U]

    base = [measure(D, 0, [(BASE, 1)])]
    one = [measure(D, 0, [((), 1)])]
    XY = tensorP(X, Y)
    f = one + base + subP(X) + subP(Y) + subP(Z) + XY
    loss = [measure(D, r, T) for r, T, _ in trP(Z)] + trP(XY)
    return (
        subP(base)
        + subP(rotateP(X))
        + subP(rotateP(Y))
        + rotateP(Z + XY)
        + tensorP(X, rotateP(X))
        + tensorP(Y, rotateP(Y))
        + subP(tensorP(f, loss))
    )


def suggest(w, s):
    return min(
        (pack(move(u, k, s=s)), tag(k) * 2 + i)
        for i, u in enumerate([w, swap(w)])
        for k in (ends(u) if s else [min(ends(u))])
    )


def compress(h):
    return [
        sum(x << (13 * i) for i, x in enumerate(h[r : r + 128]))
        for r in range(0, len(h), 128)
    ]


def reduceAt(D, s, T, H, j):
    V = Counter()
    hs = []
    for r, L, _ in T:
        if r != j + 1:
            continue
        for w, v in L:
            if w and unique(w):
                u, h = suggest(w, s)
                hs.append(h)
                V[u] += v * len(w) * 2
    for r, L, _ in H:
        if r != j:
            continue
        for w, v in L:
            if w and unique(w):
                u, h = suggest(w, s)
                hs.append(h)
                V[u] += 24 * v
    fee = measure(D, j, add(V).items())[2]
    return fee, compress(hs), len(hs), len(add(V))


def create(s, m, D, C=None, sep=3, show=False):
    if C is None:
        C = data(s, m)[0]
    v, rest = initial(C, s, sep)
    T = [(j, [(BASE, a)], 0) for j, a in v] + rest
    X, Y, Z = [root(s, T, i, D) for i in range(3)]
    H = form(D, m, (X, Y, Z))
    terms = [reduceAt(D, s, T, H, j) for j in range(m + 1)]
    tail = sum(a for j, _, a in H if j > m)
    A0 = sum(a for _, _, a in root(s, rest, 0, D))
    B0 = sum(a for _, _, a in root(s, rest, 2, D))
    rad = sum(4 * a / D**j for j, a in v)
    err = sum(x[0] for x in terms) + 24 * tail
    if show:
        print("case", s, m, D, rad, A0, B0, tail, err, err / (24 * UNIT))
        for j, (f, h, k, t) in enumerate(terms):
            print(j, "cost", f, "terms", k, t)
    return C, v, terms, tail, A0, B0, rad, err


def input_lean(s, m, D, ns, C, sep, tail, a, b):
    out = [
        "module",
        "",
        "public import Bilayer.Compact.Input",
        "",
        "@[expose] public section",
        "noncomputable section",
        "open Classical Finset Filter Topology",
        "open scoped Matrix ComplexConjugate",
        "",
        "namespace Bilayer.Triplet.Cluster.Diagram.Compact",
        "open Function Translation",
        "",
        "namespace " + ns,
        "",
        f"def chart : Chart := ⟨{s or m+2},{str(bool(s)).lower()}⟩",
        make_centre(s, m, "rest", sep, C)
        .replace("Series :=", "Parts :=")
        .replace("  packet ", "  bundle "),
        "def sourceData := input restPairs rest",
        "",
        "set_option maxRecDepth 250000",
        "set_option maxHeartbeats 140000000",
        "",
    ]
    start = "\n".join(out) + "\n"
    out += [
        f"theorem prepared : (bounded {m} sourceData && checks chart {D} sourceData &&",
        f"    accepted chart origin rest) = true := by decide +kernel",
        "",
        f"theorem sizes : leftCost chart {D} rest ≤ {a} ∧ bondCost chart {D} rest ≤ {b} := by",
        "  decide +kernel",
        "",
        f"theorem remainder : tail chart {D} {m} sourceData ≤ {tail} := by decide +kernel",
        "",
    ]
    return start, "\n".join(out) + "\n"


def certificate(s, m, D, C=None, sep=3, namespace=None, cut=640, show=False):
    ns = namespace or (("Periodic" + str(s)) if s else "Large") + str(m)
    C, v, terms, tail, a, b, rad, err = create(s, m, D, C=C, sep=sep)
    start, base = input_lean(s, m, D, ns, C, sep, tail, a, b)
    close = "\nend " + ns + "\n\nend Bilayer.Triplet.Cluster.Diagram.Compact"
    base += close
    out = [
        start.split("namespace " + ns)[0].replace(
            "Compact.Input", "Compact.Tree\npublic import Bilayer.Compact.Base" + ns
        ),
        "namespace " + ns + "\n",
        start[start.index("set_option") :],
    ]
    rest = initial(C, s, sep)[1]
    T = [(j, [(BASE, a)], 0) for j, a in v] + rest
    H = form(D, m, [root(s, T, i, D) for i in range(3)])
    out.append(f"def imageData := imageP chart {D} sourceData\n")
    for j, (fee, p, k, d) in enumerate(terms):
        goal = (
            f"theorem step{j} : LowBound chart {D} sourceData imageData {j} {fee} := by"
        )
        if k <= cut:
            h = ",\n   ".join(map(str, p))
            out.extend(
                [
                    f"def hints{j} : List ℕ :=\n  [{h}]\n",
                    f"theorem computation{j} : lowCost chart {D} sourceData {j} hints{j} ≤ {fee} := by decide +kernel\n",
                    goal,
                    f"  exact LowBound.direct (p:=hints{j}) computation{j}\n",
                ]
            )
            continue
        slabs = [[(w, v * 2 * len(w)) for r, L, _ in T if r == j + 1 for w, v in L]] + [
            [(w, 24 * v) for w, v in L] for r, L, _ in H if r == j
        ]

        def run(l, name, expr):
            counts = [len(q) for q in l]
            size = sum(counts)
            out.append(f"def seg{name} : List Rows := {expr}\n")
            if len(l) > 1 and size > cut and size > max(counts):
                a = min(range(1, len(l)), key=lambda i: abs(sum(counts[:i]) * 2 - size))
                x = run(l[:a], name + "A", f"(seg{name}).take {a}")
                y = run(l[a:], name + "B", f"(seg{name}).drop {a}")
                Z = add(x, y)
                op = f"merge data{name}A data{name}B"
                proof = f"Represents.split {a} rep{name}A rep{name}B verified{name}"
                if show:
                    print(name, len(x) + len(y), "->", len(Z))
            else:
                Z = Counter()
                hs = []
                for V in l:
                    for w, t in V:
                        if w and unique(w):
                            u, h = suggest(w, s)
                            hs.append(h)
                            Z[u] += t
                Z = add(Z)
                h = ",\n   ".join(map(str, compress(hs)))
                out.append(f"def route{name} : List ℕ :=\n  [{h}]\n")
                op = f"shifted chart route{name} seg{name}.flatten"
                proof = f"Represents.leaf route{name} verified{name}"
                if show:
                    print(name, size, len(hs), len(Z))
            words = sorted(Z, key=stamp, reverse=True)
            assert len(set(map(stamp, words))) == len(words)
            codes = ",\n    ".join(str(bits(w, Z[w])) for w in words)
            out.extend(
                [
                    f"def data{name} : Rows :=\n  (bundle 0 [\n    {codes}]).rows\n",
                    f"theorem verified{name} : eqRows ({op}) data{name} = true := by",
                    "  decide +kernel\n",
                    f"theorem rep{name} : Represents chart seg{name} data{name} :=\n  {proof}\n",
                ]
            )
            return Z

        L = run(slabs, str(j), f"blocks sourceData imageData {j}")
        assert len(L) == d and measure(D, j, L.items())[2] == fee
        out += [
            f"theorem computation{j} : rowsFee {D} {j} data{j} ≤ {fee} := by decide +kernel\n",
            goal,
            f"  exact ⟨data{j},rep{j},computation{j}⟩\n",
        ]
    out.append(close)
    return base, "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", action="store_true", help="regenerate checked integer tables"
    )
    opt = parser.parse_args()
    root = Path(__file__).resolve().parents[1] / "Bilayer" / "Compact"
    for s, ns in [(4, "Side4"), (0, "Large4")]:
        for key, src in zip(("Base" + ns, ns), certificate(s, 4, 271, namespace=ns)):
            p = root / (key + ".lean")
            src = src.strip() + "\n"
            if opt.write and (not p.exists() or p.read_text() != src):
                p.write_text(src)
            if p.read_text() != src:
                raise SystemExit("unexpected content in " + str(p))
            print("matched", p.name)


if __name__ == "__main__":
    main()
