"""Generate a sparse sixth-order comparison. All witnesses are checked in Lean.

The retained bit string only affects which products are summed before taking
absolute values. Every residual term is charged, including omitted words.
"""

import argparse
from pathlib import Path
from collections import Counter
from functools import lru_cache
from scripts.weighted import (
    source,
    degreeCap,
    finalRows,
    gathered,
    span,
    BASE,
    UNIT,
    stamp,
    compress,
    pack,
    focus,
    splice,
    unique,
    root,
    cells,
)


@lru_cache(None)
def proposal(s, n6=900):
    near, T, R = source(s, 5, 2, 4)
    old = len(T)
    z = degreeCap((near, T, R), 5, 4, (69, 100, 1, 253))[1][-1]
    U = finalRows(z, s)[0]
    assert all(not (v % (2 * len(w))) for w, v in U.items() if len(w) <= 2)
    extra = [
        (w, -v // (2 * len(w)))
        for w, v in U.items()
        if len(w) <= 2 and (s or span(w) <= 4)
    ]
    extra.sort(
        key=lambda e: (
            -abs(e[1]) * len(e[0]) * 69 ** len(e[0]) * 100 ** (2 - len(e[0])),
            e[0],
        )
    )
    extra = extra[:n6]
    X = [(6, extra[i : i + 46], 0) for i in range(0, len(extra), 46)]
    return near, T + X, [L + root(s, X, i, 271) for i, L in enumerate(R)], old


def plan(
    r, scale, k=5, m=6, exact=True, extent=2, regroup=None, *,
    penultimate=None, traces=None, actions=None
):
    near, blocks, R, _ = r
    P, Q, N, D = scale

    def weight(j, T):
        return sum(
            abs(v) * P ** len(w) * N**j * UNIT // (D**j * Q ** len(w)) + 1 for w, v in T
        )

    def split(j, T):
        for b in (True, False):
            U = [a for a in T if (len(a[0]) <= 1) == b]
            if U:
                yield j, max(len(a[0]) for a in U), weight(j, regroup(U) if regroup else U), U

    def collect(T):
        return [
            entry
            for j in range(m + 1)
            for entry in split(j, [e for i, L, _ in T if j == i for e in L])
        ]

    X, Y, Z = map(collect, R)

    def negative(T):
        return [(j, k, a, [(w, -v) for w, v in S] if S else []) for j, k, a, S in T]

    def multiply(x, y, cut=0):
        j, k, a, T = x
        r, l, b, U = y
        return (
            j + r,
            k + l,
            a * b // UNIT + 1,
            (
                [(w + v, u * t) for w, u in T for v, t in U]
                if j + r < m or (j + r == m and k + l <= extent + cut and exact)
                or (actions is not None and m < j + r <= 9 and k + l <= extent + cut)
                else []
            ),
        )

    def product(T, U, cut=0):
        return [multiply(x, y, cut) for x in T for y in U]

    def rot(x):
        j, k, a, T = x
        return j, k, a, [(focus(w), v) for w, v in T]

    def rt(T):
        return list(map(rot, T))

    def reduce0(T):
        for w, v in T:
            if not unique(w):
                yield (), 0
            else:
                f, u = splice(w)
                yield u, f * v

    def hops(V):
        for i, x in enumerate(V):
            j, l, a, T = multiply(x, rot(x))
            yield j, l, 817 * a // 1000 + 1, T
            for y in V[i + 1 :]:
                j, l, a, T = multiply(x, rot(y))
                _, _, _, U = multiply(y, rot(x))
                yield j, l, 817 * a // 500 + 1, T + U

    seed = list(split(0, [(BASE, 1)]))
    xy = product(X, Y, 1)
    z0 = [(j, l - 1, weight(j, list(reduce0(T))), list(reduce0(T))) for j, l, a, T in Z]
    xy0 = [(j, l - 1, Q * a // P + 1, list(reduce0(T))) for j, l, a, T in xy]
    raw = z0 + xy0
    if traces is not None:
        traces.extend([e for d, l, a, T in raw if d == j for e in T] for j in range(k + 1))
    F = [gathered([e for d, l, a, T in raw if d == j for e in T]) for j in range(k + 1)]
    G = [v for j, t in enumerate(F) for v in split(j, t)] + [x for x in raw if x[0] > k]
    S = [
        (j, l, 289 * a // 250 + 1, T + U)
        for (j, l, a, T), (_, _, _, U) in zip(rt(xy), negative(product(seed, xy0)))
    ]
    H = (
        negative(seed)
        + negative(rt(X))
        + negative(rt(Y))
        + rt(Z)
        + S
        + list(hops(X))
        + list(hops(Y))
        + negative(product(seed, z0))
        + negative(G)
        + negative(product(negative(X) + negative(Y) + negative(Z) + xy, G))
    )
    if actions is not None:
        actions.extend(H)
    mask = 0
    bit = 1
    tail = 0
    blocks0 = [(j, [(BASE, a)], 0) for j, a in near] + blocks
    panels = [
        [[(w, 2 * len(w) * v) for r, L, _ in blocks0 if r == j + 1 for w, v in L]]
        for j in range(m + 1)
    ]
    for j, l, a, T in H:
        keep = j < m or (j == m and l <= extent)
        if j == m - 1 and penultimate is not None:
            keep = l <= penultimate
        if keep:
            mask += bit
            panels[j].append([(w, 24 * v) for w, v in T])
        else:
            tail += a
        if j <= m:
            bit *= 2
    A, B = [sum(weight(j, T) for j, T, _ in V[len(near) :]) for V in [R[0], R[2]]]
    return panels, F, tail, A, B, mask, weight


def shell(ns, deps):
    return (
        "module\n\n"
        + "".join(
            "public import Bilayer."
            + ("Weighted." + d[1:] if d.startswith("@") else "Slices." + d)
            + "\n"
            for d in deps
        )
        + """
@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

/-! Integer witnesses generated by scripts/slices.py and checked in Lean. -/

set_option maxRecDepth 260000
set_option maxHeartbeats 320000000

namespace """
        + ns
        + "\n\n"
    )


def end(ns):
    return "\nend " + ns + "\n\nend Bilayer.Triplet.Cluster.Diagram.Slices\n"


def foundations(ns, r, F, mask):
    near, T, R, old = r
    name = ns[:-1] + "5"
    parts = []
    rows = []
    for lo in range(old, len(T), 4):
        mod = ns + "Row" + str(len(parts))
        body = shell(ns, ["Criterion", "@Base" + name])
        for index in range(lo, min(lo + 4, len(T))):
            row = "new" + str(index)
            rows.append(row)
            j, L, _ = T[index]
            vs = [cells(L)] + [cells(W[len(near) + index][1]) for W in R]
            body += f"def {row} : Record :=\n  ⟨{j}," + ",\n  ".join(vs) + "⟩\n\n"
            body += f"theorem {row}_ok : legible Weighted.{name}.chart {row} = true := by decide +kernel\n\n"
        yield mod, body + end(ns)
        parts.append(mod)
    body = shell(ns, ["Tidy"] + parts)
    body += f"""abbrev chart := Weighted.{name}.chart
abbrev row0 := Weighted.{name}.row0
abbrev nearPairs := Weighted.{name}.nearPairs
theorem start_ok : Ready chart (initial chart nearPairs) := Weighted.{name}.start_ok

def added := Weighted.{name}.added ++ [{','.join(rows)}]

theorem added_ok : Ready chart added := by
  refine Weighted.{name}.added_ok.append ?_
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with {'|'.join(['rfl']*len(rows))}
"""
    body += "".join(f"  · exact {row}_ok\n" for row in rows)
    body += """
def stock := complete chart nearPairs added

theorem degree_ok : bounded 6 (raw stock) = true := by decide +kernel

def localData : ℕ → Rows
"""
    for j, t in enumerate(F):
        body += f"  | {j} => {cells(t)}\n"
    body += "  | _ => []\n\n"
    for j in range(len(F)):
        body += f"theorem trace{j} : eqRows (tidy (layerRows {j} (kernelPlan 6 stock))) (localData {j}) = true := by\n  decide +kernel\n\n"
    k = len(F) - 1
    body += f"theorem recovered : LocalMatch {k} localData (kernelPlan 6 stock) := by\n  apply from_tidy\n  intro j hj\n  interval_cases j\n"
    body += "".join(f"  · exact trace{j}\n" for j in range(len(F)))
    body += f"""
def mask : ℕ := {mask}
def whole := response 6 {k} localData stock
def result := retain 6 mask whole
"""
    yield ns + "Base", body + end(ns)


from scripts.weighted import tree
from scripts.compact import suggest


def pivot_limit(rows, s, route=suggest):
    # The Lean pivot sort is depth limited. Zero rows with the same word can
    # all have the same key, pushing surviving terms past the recursion bound.
    seq = [(stamp(route(w, s)[0]), v) for w, v in rows if w and unique(w)]

    def over(l, budget):
        if not l:
            return False
        if budget == 0:
            active = [k for k, t in l if t]
            return active != sorted(active)
        a = l[0][0]
        return over([e for e in l[1:] if e[0] <= a], budget - 1) or over(
            [e for e in l[1:] if e[0] > a], budget - 1
        )

    if not over(seq, 72):
        return None
    if not over([e for e in seq if e[1]], 72):
        return "Clean"
    return "Deep"


def flag_leaves(d, flat, s, route=suggest):
    if "x" in d:
        flag_leaves(d["x"], flat, s, route)
        flag_leaves(d["y"], flat, s, route)
    else:
        d["rule_extra"] = pivot_limit([next(flat) for _ in range(d["size"])], s, route)


def parts(ns, s, panels, cut=690, limit=1400, *, start=0, route=suggest):
    layout = ns + "Layout"
    frame = [shell(ns, [ns + "Base"])]

    def layout_for(d):
        name = d["name"]
        frame.append(f"def seg{name} : List Rows := {d['expr']}\n")
        if "x" in d:
            keys = [stamp(w) for a in ("x", "y") for w in d[a]["z"]]
            depth = 0
            while (
                keys and max(Counter(t >> (32 - depth) for t in keys).values()) > limit
            ):
                depth += 1
            d["depth"] = depth
            for a in ("x", "y"):
                d[a]["need"] = depth
                layout_for(d[a])

    trees = [
        tree(s, t, str(j), f"panels stock result {j}", cut, route)
        for j, t in enumerate(panels) if j >= start
    ]
    for d, slabs in zip(trees, panels[start:]):
        flag_leaves(d, iter(e for rows in slabs for e in rows), s, route)
        layout_for(d)
    yield layout, "\n".join(frame) + end(ns)

    def local_file(d, body):
        name = d["name"]
        Z = d["z"]
        leaf = "h" in d
        need = d.get("need", 0)
        depth = d.get("depth", 0)

        def emit(*ll):
            body.extend(s + "\n" for s in ll)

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
            if d["rule_extra"] == "Deep":
                body[0] = shell(ns, [layout, "Deep"])
                shift, leaf_rule = "deepShift", "deep_leaf"
            elif d["rule_extra"] == "Clean":
                if "import Bilayer.Slices.Deep" not in body[0]:
                    body[0] = shell(ns, [layout, "Clean"])
                shift, leaf_rule = "cleanShift", "clean_leaf"
            else:
                shift, leaf_rule = "Compact.shifted", "Represents.leaf"
            h = ",\n   ".join(map(str, d["h"]))
            emit(
                f"def route{name} : List ℕ :=\n  [{h}]\n",
                f"theorem verified{name} : eqRows ({shift} chart route{name} seg{name}.flatten) data{name} = true := by",
                "  decide +kernel\n",
            )
            proof = f"{leaf_rule} route{name} verified{name}"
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

    records = []

    def split(d):
        title = ns + "Group" + d["name"]

        def collect(a):
            if "x" in a:
                collect(a["x"])
                collect(a["y"])
            local_file(a, out)

        if d["size"] > 5200 and "x" in d:
            left = split(d["x"])
            right = split(d["y"])
            out = [shell(ns, [left, right])]
            local_file(d, out)
        else:
            out = [shell(ns, [layout])]
            collect(d)
        records.append((title, "".join(out) + end(ns)))
        return title

    roots = [split(d) for d in trees]
    yield from records
    yield ns + "Sums", shell(ns, roots) + end(ns)


def rest(ns, s, r, panels):
    yield from parts(ns, s, panels)
    yield from prices(ns, s, r, panels, (("Early", 68, 253), ("Clear", 74, 261)))


def prices(ns, s, r, panels, settings):
    low = [finalRows(t, s)[0] for t in panels]
    for label, P, D in settings:
        _, _, tail, A, B, mask, w = plan(r, (P, 100, 1, D), exact=False)
        f = [w(j, Z.items()) for j, Z in enumerate(low)]
        assert f[:4] == [0] * 4
        key = ns + "." + label
        x = ns + label + "Tail"
        out = (
            shell(key, [ns + "Base"])
            + f"""def units : Units := ⟨{P},100,1,{D}⟩

theorem sizes : sumPlan units (xs added) ≤ {A} ∧ sumPlan units (ws added) ≤ {B} := by
  decide +kernel

theorem rest : sumPlan units (reject 6 mask whole) ≤ {tail} := by
  decide +kernel
"""
        )
        yield x, out + end(key)
        out = (
            shell(key, [ns + "Sums", x])
            + f"""def ceiling : ℕ → ℕ
  | 4 => {f[4]}
  | 5 => {f[5]}
  | 6 => {f[6]}
  | _ => 0

"""
        )
        for j in range(7):
            out += f"theorem amount{j} : amount units {j} data{j} ≤ ceiling {j} := by decide +kernel\n\n"
        out += "theorem steps (j : ℕ) (hj : j ≤ 6) : Covered chart units stock result j (ceiling j) := by\n  interval_cases j\n"
        for j in range(7):
            out += f"  · exact ⟨_,rep{j},amount{j}⟩\n"
        yield ns + label + "Price", out + end(key)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    p.add_argument("--foundation", action="store_true")
    o = p.parse_args()
    folder = Path(__file__).resolve().parents[1] / "Bilayer" / "Slices"
    for s in (0, 4):
        ns = "Small6" if s else "Wide6"
        r = proposal(s)
        panels, F, tail, A, B, mask, w = plan(r, (68, 100, 1, 253))
        files = list(foundations(ns, r, F, mask))
        if not o.foundation:
            files.extend(rest(ns, s, r, panels))
        for name, text in files:
            path = folder / (name + ".lean")
            if o.write and (not path.exists() or path.read_text() != text):
                path.write_text(text)
            if path.read_text() != text:
                raise SystemExit("Mismatch: " + str(path))
            print("matched", path.name)


if __name__ == "__main__":
    main()
