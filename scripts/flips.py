"""Marshall inequalities for solving the local bilayer price problem.

All floating-point output is discarded except natural multipliers and proposed
polynomials/Gram factors. Lean independently reconstructs every contribution.
"""

from collections import Counter, defaultdict
from math import isqrt
import scipy.sparse as sp
from scripts import dual as dl, moments as m, twelve_sdp as ts


def unpair(k):
    q = isqrt(k)
    r = k - q * q
    return (r, q) if r < q else (q, r - q)


def site(k):
    i, j = unpair(k // 2)
    x, y = ((-1) ** u * ((u + 1) // 2) for u in (i, j))
    return (x, y, (k - x - y) % 2)


def points(key):
    x, v = unpair(key // 2 - 1)
    y, z = unpair(v)
    q = (m.root, site(x), site(y), site(z))
    assert len(set(q)) == 4 and m.flabel(*q) == key
    # A common translation puts all short words inside the checked window.
    a, b = [(max(t) + min(t)) // 2 for t in zip(*q)][:2]
    return tuple((u - a, v - b, l) for u, v, l in q)


def sign(a, b):
    return 1 if (sum(a) + sum(b)) % 2 == 0 else -1


def rules(ids):
    rows = {}

    def save(name, pts, terms, flag=None):
        v = Counter()
        for key, c in terms:
            v[key] += c
        row = tuple(sorted((k, c) for k, c in v.items() if c))
        if row:
            rows.setdefault(row, (name, pts, flag))

    for k in sorted(ids):
        if k == 0:
            continue
        if k % 2:
            p = (m.root, site(k // 2))
            assert m.slabel(*p) == k
            save("diagonal", p, [(k, sign(*p))])
            continue
        a, b, c, d = points(k)
        if max(abs(t) for pt in (a, b, c, d) for t in pt[:2]) > 6:
            continue
        for i, j, s, t in [(a, b, c, d), (a, c, d, b), (a, d, b, c)]:
            u, v, w = m.flabel(i, j, s, t), m.flabel(i, s, j, t), m.flabel(i, t, j, s)
            h = sign(i, j) * sign(s, t)
            save("quadruple", (i, j, s, t), [(u, 3 * h), (v, 3 * h), (w, -2 * h)])
            for x, y, l, r in [(i, j, s, t), (s, t, i, j)]:
                for e in [1, -1]:
                    save(
                        "paired",
                        (x, y, l, r),
                        [
                            (m.slabel(x, y), 10 * sign(x, y)),
                            (u, 4 * e),
                            (v, -e),
                            (w, -e),
                        ],
                        e == 1,
                    )
    return sorted(rows.items())


class Patch(ts.Patch):
    def insert(self, g, p, ix, ids):
        super().insert(g, p, ix)
        self.rows = rules(ids)
        i, j, x = [], [], []
        for pos, (row, _) in enumerate(self.rows):
            for key, c in row:
                i.append(pos)
                j.append(ix(key))
                x.append(c / 30)
        p.add(sp.coo_matrix((x, (i, j)), shape=(len(self.rows), p.m)), "ge", "flips")

    def subtract(self, p, local):
        super().subtract(p, local)
        for v, (row, _) in zip(p.y["flips"], self.rows):
            for key, c in row:
                local[key] -= v / 30 * c

    def finish(self, p, A):
        super().finish(p, A)
        A.bills = []
        A.all_terms = defaultdict(int, A.Y)
        for v, (row, spec) in zip(p.y["flips"], self.rows):
            weight = round(float(v) * dl.R / 30)
            if weight <= 0 or v < 2e-8:
                continue
            A.bills.append((spec, weight))
            for key, c in row:
                z = c * weight
                A.L[key, 0] -= 24 * z
                A.all_terms[key, 0] += z
        print("signed rules", len(self.rows), len(A.bills), flush=True)


def literal(bill):
    (name, pts, flag), c = bill
    buf = " ".join(f"(({x},{y}),{str(bool((x+y+l)%2)).lower()})" for x, y, l in pts)
    if flag is not None:
        buf += " " + str(flag).lower()
    return f"(.{name} {buf},{c})"


def extend(A, text):
    text = ts.extend(A, text)
    rows = ",\n   ".join(map(literal, A.bills))
    extra = f"""def signedRows : List (Dynamic.Flips.Rule × ℕ) :=
  [{rows}]

def paid : Lin :=
  {dl.litLin(A.all_terms)}

theorem paid_eq : Lin.compact (patch ++ Dynamic.Flips.sums signedRows) = paid := by
  exact eq_of_beq (by decide +kernel)

"""
    assert "kinetic patch budget" in text and "exact accepted" in text
    return (
        text.replace(
            "public import Bilayer.Wide.Block",
            "public import Bilayer.Wide.Block\npublic import Bilayer.Flips.Extend",
        )
        .replace("def remainder :", extra + "def remainder :")
        .replace("kinetic patch budget", "kinetic paid budget")
        .replace("budget kinetic patch", "budget kinetic paid")
        .replace(
            "  exact accepted",
            "  refine Dynamic.Flips.add_sums signedRows ?_ paid_eq\n  exact accepted",
        )
    )
