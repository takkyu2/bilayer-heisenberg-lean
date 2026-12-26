"""Build the alternative signed budget for 239 ≤ D ≤ 242.

Only the 1935 short rows are exported. The kernel recomputes the partition,
all scalar products and every price, including discarded terms.
"""

import argparse
from collections import Counter, defaultdict
from math import isqrt
from pathlib import Path
from scripts import seventh as sev, overlap as ol
from scripts.slices import plan, finalRows, UNIT


def triples(rows):
    terms = defaultdict(list)
    for w, c in rows:
        if len(w) != 3 or not c:
            continue
        stamps = tuple(sorted(a for z in w for a in z))
        terms[stamps].append((w, c))
    for z, block in terms.items():
        v = Counter()
        for w, t in block:
            for e in w:
                v[e] += t
        x = sum(t for w, t in block) ** 2 + 2 * (
            sum(t * t for w, t in block) + sum(b * b for b in v.values())
        )
        yield block[0][0], isqrt(x // 9) + 1


def quote(X, D, P=68, Q=100, full=False):
    s = (P, Q, 1, D)
    panels, F, tail, _, _, mask, w = plan(
        X, s, k=6, m=7, regroup=ol.grouped, extent=2, penultimate=3
    )

    def price(rows):
        return sum(w(j, ol.grouped([e for d, t, _ in rows if d == j for e in t])) for j in range(8))

    root0, _, R, _ = X
    L, Y = [r[len(root0) :] for r in (R[0], R[2])]
    a, b = max(price(L), w(L[0][0], L[0][1]) + price(L[1:])), price(Y)
    M = Counter()
    fees = []
    for j, t in enumerate(panels):
        M = Counter({k: D * v for k, v in M.items()})
        H = finalRows(t, 0)[0]
        M.update(H)
        if j < 6:
            fees.append(w(j, ol.grouped(M.items())))
        elif j == 6:
            assert max(len(k) for k, v in M.items() if v) == 3
            hi = w(j, triples(M.items()))
            M = Counter({k: v for k, v in M.items() if len(k) <= 2 and v})
            lo = w(j, M.items())
            carry = M
            fees.append(hi + lo)
        else:
            low7 = w(j, ol.grouped(M.items()))
            fees.append(hi + low7)
    print(
        D,
        P,
        Q,
        "tail sizes",
        tail,
        a,
        b,
        "prices",
        hi,
        lo,
        low7,
        "fees",
        fees,
        "cost",
        (max(fees) / 24 + tail) / UNIT,
        flush=True,
    )
    return a, b, tail, hi, lo, low7, max(fees), carry


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    parser.add_argument("--denominator", type=int, choices=(239, 240, 241, 242), default=242)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    d = args.denominator
    ns = {242: "Contour", 241: "Paired", 240: "LevelFive", 239: "Below"}[d]
    a, b, tail, hi, lo, low7, fee, m = quote(sev.centre(), d)
    _, s = sev.carry(m)
    s = (
        s.replace("seventh.py", "contour.py")
        .replace("namespace Wide7", f"namespace {ns}")
        .replace("end Wide7", f"end {ns}")
    )
    s = s.replace(
        f"end {ns}",
        f"""def units : Units := ⟨68,100,1,{d}⟩
def bill : ℕ := {fee}
def restBill : ℕ := {tail}
def firstBill : ℕ := {a}
def jointBill : ℕ := {b}
def longCost : ℕ := {hi}

end {ns}""",
    )
    dst = args.out or Path(f"Bilayer/{ns}/Expense")
    file = dst / "Table.lean"
    if args.write:
        dst.mkdir(exist_ok=True, parents=True)
        file.write_text(s)
    if file.read_text() != s:
        raise ValueError("Different witness: " + str(file))
    print("matched", file)


if __name__ == "__main__":
    main()
