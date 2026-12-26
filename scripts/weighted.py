"""Generate witnesses for the rationally weighted fifth-order estimate.

Only the Python standard library is used. The compressed rows, all signed
merges, and all upper bounds are rechecked by kernel reduction in Lean.
"""

from collections import Counter
from functools import lru_cache
import argparse
from pathlib import Path
from scripts.centre import data, add, bits, ends, focus, pack, splice
from scripts.compact import initial, root, BASE, UNIT, stamp, suggest, unique, compress


def span(w):
    return max(max(l) - min(l) for l in zip(*ends(w)))


@lru_cache(None)
def source(s, m, pairs, width, part=46, keep=0):
    C = data(s, m)[0]
    C = [
        Counter(
            {
                w: v
                for w, v in V.items()
                if (s or span(w) <= width)
                and (j < m or (len(w) <= pairs and abs(v) >= keep))
            }
        )
        for j, V in enumerate(C)
    ]
    near, rest = initial(C, s, 3)
    blocks = [
        (j, L[i : i + part], 0) for j, L, _ in rest for i in range(0, len(L), part)
    ]
    T = [(j, [(BASE, a)], 0) for j, a in near] + blocks
    R = [root(s, T, i, 271) for i in range(3)]
    return near, blocks, R


def gathered(rows):
    Z = Counter()
    for w, v in rows:
        if unique(w):
            Z[pack(w)] += v
    return sorted(
        [(w, v) for w, v in Z.items() if v], key=lambda t: stamp(t[0]), reverse=True
    )


def degreeCap(r, m, k, scale):
    near, blocks, R = r
    P, Q, N, D = scale

    def measure(j, T):
        return (
            j,
            T,
            sum(
                abs(v) * P ** len(w) * N**j * UNIT // (D**j * Q ** len(w)) + 1
                for w, v in T
            ),
        )

    def collect(T):
        return [
            measure(j, [e for i, L, _ in T if j == i for e in L]) for j in range(m + 1)
        ]

    X, Y, Z = map(collect, R)

    def negate(T):
        return [(j, None if t is None else [(w, -v) for w, v in t], a) for j, t, a in T]

    def multiply(u, v):
        j, T, a = u
        l, U, b = v
        return (
            j + l,
            [(w + y, x * z) for w, x in T for y, z in U] if j + l <= m else None,
            a * b // UNIT + 1,
        )

    def product(T, U):
        return [multiply(x, y) for x in T for y in U]

    def rot(x):
        j, T, a = x
        return (j, [(focus(w), t) for w, t in T] if j <= m else None, a)

    def rt(T):
        return list(map(rot, T))

    def reduce0(T):
        for w, v in T:
            if not unique(w):
                yield (), 0
            else:
                f, u = splice(w)
                yield u, f * v

    def pair(T):
        return [
            (j, list(reduce0(t)) if j <= m else None, Q * a // P + 1) for j, t, a in T
        ]

    def hops(V):
        for i, x in enumerate(V):
            j, r, f = multiply(x, rot(x))
            yield j, r, 817 * f // 1000 + 1
            for y in V[i + 1 :]:
                j, r, f = multiply(x, rot(y))
                _, u, _ = multiply(y, rot(x))
                yield j, r + u if j <= m else None, 817 * f // 500 + 1

    base = [measure(0, [(BASE, 1)])]
    XY = product(X, Y)
    trZ = [measure(j, list(reduce0(t))) for j, t, _ in Z]
    trXY = pair(XY)
    raw = trZ + trXY
    F = [
        measure(j, gathered([e for l, t, a in raw if l == j for e in t]))
        for j in range(k + 1)
    ]
    G = F + [t for t in raw if t[0] > k]
    S = [
        (j, r + t if j <= m else None, 289 * f // 250 + 1)
        for (j, r, f), (_, t, _) in zip(rt(XY), negate(product(base, trXY)))
    ]
    H = (
        negate(base)
        + negate(rt(X))
        + negate(rt(Y))
        + rt(Z)
        + S
        + list(hops(X))
        + list(hops(Y))
        + negate(product(base, trZ))
        + negate(G)
        + negate(product(negate(X) + negate(Y) + negate(Z) + XY, G))
    )
    tail = sum(v for j, _, v in H if j > m)
    A, B = [sum(measure(j, t)[2] for j, t, _ in L[len(near) :]) for L in (R[0], R[2])]
    u = sum(4 * v * (N / D) ** j for j, v in near)
    T = [(j, [(BASE, a)], 0) for j, a in near] + blocks
    tables = []
    for j in range(m + 1):
        slabs = [[(w, v * 2 * len(w)) for r, L, _ in T if r == j + 1 for w, v in L]] + [
            [(w, 24 * v) for w, v in L] for r, L, _ in H if r == j
        ]
        tables.append(slabs)
    return measure, tables, F, tail, A, B, u


def finalRows(T, s, route=suggest):
    Z = Counter()
    h = []
    for V in T:
        for w, t in V:
            if w and unique(w):
                u, d = route(w, s)
                h.append(d)
                Z[u] += t
    return add(Z), h


def score(s, m, pr, w, k, scale, show=True, keep=0):
    src = source(s, m, pr, w, keep=keep)
    measure, tables, F, tail, A, B, u = degreeCap(src, m, k, scale)
    fees = []
    for j, T in enumerate(tables):
        Z, h = finalRows(T, s)
        fee = measure(j, list(Z.items()))[2]
        fees.append(fee)
        if show:
            print(j, len(T), sum(map(len, T)), len(h), max(map(len, T)), len(Z), fee)
    h = [u, A / UNIT, B / UNIT, (sum(fees) + 24 * tail) / (24 * UNIT)]
    if show:
        print(
            s,
            m,
            scale,
            "tail",
            tail,
            "A B",
            A,
            B,
            "F",
            [len(t) for _, t, _ in F],
            "ue",
            h,
            flush=True,
        )
    return h


def shell(ns, deps):
    return (
        "module\n\n"
        + "".join("public import Bilayer.Weighted." + d + "\n" for d in deps)
        + """
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

/-! Integer witnesses generated by scripts/weighted.py and checked in Lean. -/

set_option maxRecDepth 260000
set_option maxHeartbeats 180000000

namespace """
        + ns
        + "\n\n"
    )


def end(ns):
    return "\nend " + ns + "\n\nend Bilayer.Triplet.Cluster.Diagram.Weighted\n"


def cells(T):
    if not T:
        return "[]"
    return (
        "(bundle 0 [\n    " + ",\n    ".join(str(bits(w, q)) for w, q in T) + "]).rows"
    )


def make_base(ns, s, src, m, k, F):
    near, blocks, R = src
    out = shell(ns, ["Join"])
    out += f"def chart : Chart := ⟨{s or 6},{str(bool(s)).lower()}⟩\n"
    out += f"def nearPairs : List (ℕ × ℕ) := {near}\n"
    out += "theorem start_ok : Ready chart (initial chart nearPairs) :=\n  List.all_eq_true.mp (by decide +kernel)\n\n"
    names = []
    for i, (j, L, _) in enumerate(blocks):
        row = "row" + str(i)
        names.append(row)
        e = [cells(L)] + [cells(V[len(near) + i][1]) for V in R]
        out += f"def {row} : Record :=\n  ⟨{j}," + ",\n  ".join(e) + "⟩\n\n"
        out += f"theorem {row}_ok : legible chart {row} = true := by decide +kernel\n\n"
    out += "def added : Records := [" + ",".join(names) + "]\n"
    out += (
        "theorem added_ok : Ready chart added := by\n  intro e he\n  simp only [added,List.mem_cons,List.not_mem_nil,or_false] at he\n  rcases he with "
        + "|".join(["rfl"] * len(names))
        + "\n"
    )
    out += "".join(f"  · exact {x}_ok\n" for x in names) + "\n"
    out += "def stock := complete chart nearPairs added\n"
    out += (
        f"theorem degree_ok : bounded {m} (raw stock) = true := by decide +kernel\n\n"
    )
    out += "def localData : ℕ → Rows\n"
    for j, T, _ in F:
        out += f"  | {j} => {cells(T)}\n"
    out += "  | _ => []\n\n"
    for j in range(k + 1):
        out += f"theorem trace{j} : eqRows (gathered (layerRows {j} (lossAt {m} stock))) (localData {j}) = true := by\n  decide +kernel\n\n"
    out += f"theorem recovered : LocalMatch {k} localData (lossAt {m} stock) := by\n  apply LocalMatch.of_gather\n  intro j hj\n  interval_cases j\n"
    out += "".join(f"  · exact trace{j}\n" for j in range(k + 1)) + "\n"
    out += f"def result := effect {m} {k} localData stock\n"
    out += end(ns)
    return out


def make_case(s=4, scale=(3, 4, 1, 264), m=5, k=4, keep=0):
    ns = "Small5" if s else "Wide5"
    r = source(s, m, 2, 4, keep=keep)
    measure, tables, F, tail, A, B, u = degreeCap(r, m, k, scale)
    return ns, r, measure, tables, F, tail, A, B, u


def tree(s, slabs, name, expr, cut, route=suggest):
    # A leaf does not assume the supplied translation is canonical.
    size = sum(map(len, slabs))
    info = dict(size=size, name=name, expr=expr)
    if size <= cut:
        z, h = finalRows(slabs, s, route)
        return dict(info, z=z, h=compress(h))
    if len(slabs) > 1 and max(map(len, slabs)) < size:
        k = min(
            range(1, len(slabs)), key=lambda k: abs(2 * sum(map(len, slabs[:k])) - size)
        )
        x = tree(s, slabs[:k], name + "A", f"seg{name}.take {k}", cut, route)
        y = tree(s, slabs[k:], name + "B", f"seg{name}.drop {k}", cut, route)
        rule = "merge_parts"
    else:
        k = size // 2
        r = sum(slabs, [])
        x = tree(s, [r[:k]], name + "A", f"[seg{name}.flatten.take {k}]", cut, route)
        y = tree(s, [r[k:]], name + "B", f"[seg{name}.flatten.drop {k}]", cut, route)
        rule = "merge_rows"
    z = add(x["z"], y["z"])
    return dict(info, z=z, x=x, y=y, k=k, rule=rule)


def segments(ns, s, tables, cut=580, limit=1500):
    sections = []
    count = 0

    def start():
        nonlocal count
        count = 0
        fn = ns + "P" + str(len(sections))
        prev = sections[-1][0] if sections else "Base" + ns
        sections.append((fn, [shell(ns, [prev])]))

    def emit(*args):
        sections[-1][1].extend(x + "\n" for x in args)

    def go(d, need=0):
        nonlocal count
        name = d["name"]
        Z = d["z"]
        leaf = "h" in d
        if leaf and count > 6400:
            start()
        emit(f"def seg{name} : List Rows := {d['expr']}\n")
        depth = 0
        if not leaf:
            keys = [stamp(w) for a in ("x", "y") for w in d[a]["z"]]
            while (
                keys and max(Counter(t >> (32 - depth) for t in keys).values()) > limit
            ):
                depth += 1
            go(d["x"], depth)
            go(d["y"], depth)
        words = sorted(Z, key=stamp, reverse=True)
        assert len(set(map(stamp, words))) == len(words)

        def data(words, level, post):
            a = f"data{name}{post}"
            if level == max(need, depth):
                emit(f"def {a} : Rows := {cells([(w,Z[w]) for w in words])}\n")
                return
            w1 = []
            w2 = []
            for w in words:
                (w1 if stamp(w) >> (31 - level) & 1 else w2).append(w)
            data(w1, level + 1, post + "H")
            data(w2, level + 1, post + "L")
            emit(f"def {a} : Rows := {a}H ++ {a}L\n")

        data(words, 0, "")
        if leaf:
            h = ",\n   ".join(map(str, d["h"]))
            emit(
                f"def route{name} : List ℕ :=\n  [{h}]\n",
                f"theorem verified{name} : eqRows (Compact.shifted chart route{name} seg{name}.flatten) data{name} = true := by",
                "  decide +kernel\n",
            )
            proof = f"Represents.leaf route{name} verified{name}"
            count += d["size"]
        else:

            def join(level, post):
                v = "verified" + name + post
                if level == depth:
                    pr = f"MergeOK.checked (by decide +kernel)"
                else:
                    join(level + 1, post + "H")
                    join(level + 1, post + "L")
                    pr = f"MergeOK.cat {v}H {v}L"
                emit(
                    f"theorem {v} : MergeOK data{name}A{post} data{name}B{post} data{name}{post} :=",
                    f"  {pr}\n",
                )

            join(0, "")
            proof = f"{d['rule']} {d['k']} rep{name}A rep{name}B verified{name}"
        emit(
            f"theorem rep{name} : Represents chart seg{name} data{name} :=",
            f"  {proof}\n",
        )

    for j, slabs in enumerate(tables):
        if j in (0, 4, 5):
            start()
        go(tree(s, slabs, str(j), f"panels stock result {j}", cut))
    return [(w, "".join(l) + end(ns)) for w, l in sections]


def prices(ns, s, r, tables, prev):
    low = [finalRows(t, s)[0] for t in tables]
    # The inner and outer estimates use different pair weights on the same rows.
    for name, P, N, D in (
        ("Near", 76, 1, 263),
        ("Sharp", 86, 1, 276),
        ("Entry", 68, 5, 1296),
        ("Target", 74, 1, 270),
        ("Turn", 70, 1, 258),
        ("Bend", 76, 1, 267),
        ("Step", 69, 1, 256),
        ("Reach", 74, 1, 264),
    ):
        scale = (P, 100, N, D)
        f, _, _, t, A, B, u = degreeCap(r, 5, 4, scale)
        key = ns + "." + name
        fees = [f(j, list(z.items()))[2] for j, z in enumerate(low)]
        assert fees[:4] == [0] * 4
        body = shell(key, ["Base" + ns])
        body += f"""def units : Units := ⟨{P},100,{N},{D}⟩

theorem sizes : sumPlan units (xs added) ≤ {A} ∧ sumPlan units (ws added) ≤ {B} := by
  decide +kernel

theorem rest : unpaid units 5 result ≤ {t} := by
  decide +kernel
"""
        yield ns + name + "Tail", body + end(key)
        body = shell(key, [prev, ns + name + "Tail"])
        body += f"""def ceiling : ℕ → ℕ
  | 4 => {fees[4]}
  | 5 => {fees[5]}
  | _ => 0

"""
        for j in range(6):
            body += f"theorem amount{j} : amount units {j} data{j} ≤ ceiling {j} := by decide +kernel\n\n"
        body += "theorem steps (j : ℕ) (hj : j ≤ 5) : Covered chart units stock result j (ceiling j) := by\n  interval_cases j\n"
        for j in range(6):
            body += f"  · exact ⟨_,rep{j},amount{j}⟩\n"
        yield ns + name + "Price", body + end(key)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    opt = p.parse_args()
    folder = Path(__file__).resolve().parents[1] / "Bilayer" / "Weighted"
    for s in (4, 0):
        ns, r, measure, tables, F, tail, A, B, u = make_case(s)
        parts = segments(ns, s, tables)
        for name, text in (
            [("Base" + ns, make_base(ns, s, r, 5, 4, F))]
            + parts
            + list(prices(ns, s, r, tables, parts[-1][0]))
        ):
            path = folder / (name + ".lean")
            if opt.write and (not path.exists() or path.read_text() != text):
                path.write_text(text)
            if path.read_text() != text:
                raise SystemExit("Mismatch: " + str(path))
            print("matched", path.name)


if __name__ == "__main__":
    main()
