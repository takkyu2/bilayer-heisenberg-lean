"""Seventh order sparse centre, cut after six orders and signed residual.

All output is candidate Lean source.  Only theorems checked in Lean
are used to compute the physical gap.  Run from the project root.
"""

import argparse
from pathlib import Path
from collections import Counter
from fractions import Fraction

from scripts import slices
from scripts.slices import proposal, plan, root, span, finalRows, cells, stamp
from scripts.overlap import grouped

NS = "Wide7"
SCALE = 68, 100, 1, 244


def centre():
    near, blocks, rooted, _ = proposal(0)
    z = plan(proposal(0), SCALE, extent=3)[0][-1]
    candidate = finalRows(z, 0)[0]
    # The order-six expansion can be regrouped before rounding the next
    # coefficients.  The verification does not assume exact divisibility.
    extra = [
        (w, round(Fraction(-v, 2 * len(w))))
        for w, v in candidate.items()
        if len(w) <= 2 and span(w) <= 4
    ]
    extra.sort(
        key=lambda e: (
            -abs(e[1]) * len(e[0]) * 69 ** len(e[0]) * 100 ** (2 - len(e[0])),
            e[0],
        )
    )
    extra = extra[:1350]
    more = [(7, extra[i:i + 46], 0) for i in range(0, len(extra), 46)]
    return near, blocks + more, [
        old + root(0, more, i, 271) for i, old in enumerate(rooted)
    ], len(blocks)


def fix(s):
    return s.replace("scripts/slices.py", "scripts/seventh.py").replace(
        "import Bilayer.Slices.Wide7", "import Bilayer.Seventh.Tables.Wide7"
    ).replace("maxRecDepth 260000", "maxRecDepth 1000000").replace(
        "maxHeartbeats 320000000", "maxHeartbeats 0"
    )


def header(*deps):
    return fix(slices.shell(NS, deps))


def end():
    return slices.end(NS)


def bases(r, F, mask):
    near, T, R, start = r
    names, modules = [], []
    for lo in range(start, len(T), 4):
        body = header("Wide6Base")
        for i in range(lo, min(lo + 4, len(T))):
            name = "row" + str(i)
            names.append(name)
            vs = [cells(T[i][1])] + [cells(r[len(near) + i][1]) for r in R]
            body += f"def {name} : Record :=\n  ⟨7," + ",\n  ".join(vs) + "⟩\n\n"
            body += (
                f"theorem {name}_ok : legible Wide6.chart {name} = true := by\n"
                "  decide +kernel\n\n"
            )
        mod = NS + "Row" + str(len(modules))
        yield mod, body + end()
        modules.append(mod)

    body = header("Tidy", *modules)
    body += f"""abbrev chart := Wide6.chart
abbrev row0 := Wide6.row0
abbrev nearPairs := Wide6.nearPairs
theorem start_ok : Ready chart (initial chart nearPairs) := Wide6.start_ok

def added := Wide6.added ++ [{','.join(names)}]

theorem added_ok : Ready chart added := by
  refine Wide6.added_ok.append ?_
  intro e he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with {'|'.join(['rfl'] * len(names))}
"""
    body += "".join(f"  · exact {name}_ok\n" for name in names)
    body += f"""
def stock := complete chart nearPairs added

theorem degree_ok : bounded 7 (raw stock) = true := by decide +kernel

def localData : ℕ → Rows
  | 6 => {cells(F[6])}
  | j => Wide6.localData j

def mask : ℕ := {mask}
def whole := response 7 6 localData stock
def result := retain 7 mask whole
"""
    yield NS + "Base", body + end()


def reused():
    body = header(NS + "Base", "Wide6Sums").replace(
        "@[expose]", "public import Bilayer.Seventh.Preserve.Mask\n\n@[expose]"
    )
    body += """
theorem via (j : ℕ) (hj : j ≤ 5) :
    layerRows j (kernelPlan 7 stock) = layerRows j (kernelPlan 6 Wide6.stock) ∧
    (panels stock result j).flatten = (panels Wide6.stock Wide6.result j).flatten :=
  ⟨Preserve.same_kernel.rows hj,Preserve.same_panels Preserve.same_retain j hj⟩"""
    for j in range(6):
        body += f"""
abbrev data{j} := Wide6.data{j}

theorem rep{j} : Represents chart (panels stock result {j}) data{j} := by
  intro n hc hs z hz
  rw [(via {j} (by decide)).2]
  exact Wide6.rep{j} hc hs hz

theorem old{j} : ∀ n z, value n z (localData {j}) =
    value n z (layerRows {j} (kernelPlan 7 stock)) := by
  rw [(via {j} (by decide)).1]
  exact Wide6.recovered {j} (by decide)
"""
    yield NS + "Old", body + end()


def across(panels):
    for name, text in slices.parts(NS, 0, panels, start=6):
        text = fix(text)
        if name in {NS + "Group6", NS + "Group7"}:
            # The price proof and the merging proof can consume the same
            # rows independently. No price is used to prove a merge.
            j = name[-1]
            begin = text.index("def data" + j)
            end_defs = text.index("theorem verified" + j)
            module = NS + "Data" + j
            yield module, header(NS + "Base") + text[begin:end_defs] + end()
            text = (text[:begin] + text[end_defs:]).replace(
                "@[expose]",
                "public import Bilayer.Seventh.Tables." + module + "\n\n@[expose]",
            )
        yield name, text


def carry(rows):
    """The uncharged part of the order-six partial sum, in merge order."""
    low = [(w, v) for w, v in rows.items() if v and len(w) <= 2]
    low.sort(key=lambda kv: stamp(kv[0]), reverse=True)
    body = header(NS + "Base")
    blocks = []
    for i in range(0, len(low), 280):
        name = f"partial{i}"
        blocks.append(name)
        body += f"def {name} : Rows := {cells(low[i:i+280])}\n\n"
    body += "def shortSix : Rows := " + " ++ ".join(blocks) + "\n"
    return NS + "Carry", body + end()


def checks(r, panels, tail, weight):
    near, _, rooted, _ = r

    def price(rows):
        return sum(
            weight(j, grouped([e for d, t, _ in rows if d == j for e in t]))
            for j in range(8)
        )

    X, Z = [rows[len(near):] for rows in (rooted[0], rooted[2])]
    a = max(price(X), weight(X[0][0], X[0][1]) + price(X[1:]))
    b = price(Z)
    m = Counter()
    fees = []
    for j, t in enumerate(panels):
        m = Counter({k: 244 * v for k, v in m.items()})
        m.update(finalRows(t, 0)[0])
        fees.append(weight(j, grouped(m.items())))
        if j == 6:
            yield carry(m)
            print("three pairs", weight(6, [(w, v) for w, v in m.items() if v and len(w) > 2]), flush=True)
    print("A B tail fees", a, b, tail, fees, flush=True)
    body = header(NS + "Base").replace(
        "@[expose]", "public import Bilayer.Overlap.Response\n\n@[expose]"
    )
    body += f"""open Overlap

def units : Units := ⟨68,100,1,244⟩
def bill : ℕ := {max(fees)}
def restBill : ℕ := {tail}
def firstBill : ℕ := {a}
def jointBill : ℕ := {b}
"""
    yield NS + "Unit", body + end()
    body = header(NS + "Unit") + """
open Overlap

theorem sizes : budget units 7 (xs added) ≤ firstBill ∧ budget units 7 (ws added) ≤ jointBill ∧
    sumPlan units (xs (added.take 1)) + budget units 7 (xs added.tail) ≤ firstBill := by
  decide +kernel
"""
    yield NS + "Sizes", body + end()
    body = header(NS + "Unit") + """
open Overlap

theorem rest : sumPlan units (reject 7 mask (response' 7 6 localData stock)) ≤ restBill := by
  decide +kernel
"""
    yield NS + "Tail", body + end()


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Seventh/Tables"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)

    def emit(files):
        for name, code in files:
            path = args.out / (name + ".lean")
            if args.write:
                path.write_text(code)
            if code != path.read_text():
                raise ValueError("Different witness: " + str(path))
            print("matched", path.name, flush=True)

    r = centre()
    traces = []
    panels, F, tail, _, _, mask, weight = plan(
        r, SCALE, k=6, m=7, regroup=grouped, penultimate=3, traces=traces
    )
    print("panels", [sum(map(len, q)) for q in panels], "trace",
          len(traces[6]), len(F[6]), len(set(stamp(w) for w, v in F[6])), flush=True)
    emit(bases(r, F, mask))
    emit(reused())
    emit(checks(r, panels, tail, weight))
    emit(across(panels))


if __name__ == "__main__":
    run()
