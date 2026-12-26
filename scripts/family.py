"""Ground-state stationarity for two current probes sharing one root.

Rows and integer multipliers are only proposals. The sign, the coefficients
of the Hamiltonian and the observable indices are checked by Station.family.
"""

from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np
from scripts import moments as m, flips, dual as dl, station as st


def add(*p):
    d = Counter()
    for t in p:
        d.update(t)
    return {a: b for a, b in d.items() if b}


def scale(a, u):
    return {k: t * a for k, t in u.items() if t * a}


def sub(p, q):
    return add(p, scale(-1, q))


def dot(i, j):
    return {0: 3} if i == j else {m.slabel(i, j): 1}


def shared(i, j, k):
    return {0: 3, m.slabel(i, j): -2} if j == k else dot(j, k)


def f(i, j, k, l):
    if i == j:
        return scale(3, dot(k, l))
    if k == l:
        return scale(3, dot(i, j))
    if i == k:
        return shared(i, j, l)
    if j == k:
        return shared(j, i, l)
    if i == l:
        return shared(i, j, k)
    if j == l:
        return shared(j, i, k)
    return {m.flabel(i, j, k, l): 1}


def mix(i, j, t, k, l):
    d = scale(-2 if t == i else 2 if t == j else 0, f(i, j, k, l))

    def path(x, y, z):
        return sub(f(t, z, x, y), f(t, y, x, z))

    if j == k and i == l or j == l and i == k:
        return add(d, scale(2, sub(dot(t, i), dot(t, j))))
    if j == k:
        return add(d, path(i, j, l))
    if j == l:
        return add(d, path(i, j, k))
    if i == k:
        return sub(d, path(j, i, l))
    if i == l:
        return sub(d, path(j, i, k))
    return d


@lru_cache(None)
def raw(i, j, k, l):
    def path(x, y, z):
        return sub(mix(i, j, z, x, y), mix(i, j, y, x, z))

    def sign(x):
        return -2 if i == x else 2 if j == x else 0

    d = Counter()
    for a in m.dirs:
        x = m.move(l, a)
        y = m.move(k, a)
        p = scale(2 * (sign(k) - sign(l)), dot(i, j)) if x == k else path(k, l, x)
        u = sub(p, {} if y == l else path(l, k, y))
        for b, c in u.items():
            d[b, int(a == m.rung)] += c
    return {k: s for k, s in d.items() if s}


def diff(i, j, k, l):
    return sub(raw(i, j, k, l), raw(k, l, i, j))


assert (
    sorted([i, d, q] for (i, d), q in diff(m.root, m.rung, m.root, m.east).items())
    == st.constraint
)


def lint(a):
    return tuple(sorted((i, d, q) for (i, d), q in a.items() if q))


def basis(limit=5):
    r = m.root
    seen = set()
    for i in m.ball(limit):
        if i == r:
            continue
        for k in m.ball(limit):
            for j in sorted(m.orbit(k)):
                if j in (i, r) or m.dist(i, j) > limit:
                    continue
                row = diff(r, i, r, j)
                key = lint(row)
                if key and key not in seen:
                    yield i, j, key
                    seen.update((key, lint(scale(-1, row))))


def options(g, ids, lim=4):
    cols = set(ids)
    allrows = list(basis(lim))
    missing = Counter(a for i, j, w in allrows for a, d, q in w if a not in cols)
    while True:
        block = {i for i, v in missing.items() if v == 1}
        kept = [t for t in allrows if not any(a in block for a, d, q in t[2])]
        if len(kept) == len(allrows):
            break
        allrows = kept
        missing = Counter(a for i, j, w in allrows for a, d, q in w if a not in cols)
    return allrows


class Patch(flips.Patch):
    def further(self, g, p, ix, ids):
        self.station = [
            (i, j, t)
            for i, j, t in options(g, set(ids), 3)
            if list(map(list, t)) != st.constraint
        ]
        for i, j, row in self.station:
            for k, d, q in row:
                ix(k)
            a = np.zeros(p.m)
            for k, d, q in row:
                a[ix(k)] += q * g**d
            p.add(a, "eq", ("pair", i, j))

    def subtract(self, p, local):
        super().subtract(p, local)
        for i, j, row in self.station:
            coefficient = p.y["pair", i, j][0]
            for k, d, q in row:
                local[k] -= coefficient * q * p.g**d

    def finish(self, p, A):
        super().finish(p, A)
        A.station = []
        A.adjusted = defaultdict(int, A.all_terms)
        for i, j, row in self.station:
            z = round(float(p.y["pair", i, j][0]) * dl.R)
            if not z:
                continue
            A.station.append((i, j, z))
            for k, d, q in row:
                A.adjusted[k, d] += z * q
                A.L[k, d] -= 24 * z * q
        print("adjustments", len(A.station), flush=True)


def addr(p):
    x, y, z = p
    return f"(({x},{y}),{str(bool((x+y+z)%2)).lower()})"


def extend(A, text):
    s = flips.extend(A, text)
    rows = ",\n   ".join(f"({addr(i)},{addr(j)},{a})" for i, j, a in A.station)
    term = f"""def stations : List Station.Entry :=
  [{rows}]

def paidWithStation : Lin :=
  {dl.litLin(A.adjusted)}

theorem sum_eq : Lin.compact (paid ++ Station.family stations) = paidWithStation := by
  exact eq_of_beq (by decide +kernel)

"""
    assert "kinetic paid budget" in s
    return (
        s.replace(
            "public import Bilayer.Flips.Extend", "public import Bilayer.Station.Family"
        )
        .replace("def remainder :", term + "def remainder :")
        .replace("kinetic paid budget", "kinetic paidWithStation budget")
        .replace("budget kinetic paid", "budget kinetic paidWithStation")
        .replace(
            "  refine Dynamic.Flips.add_sums",
            "  refine Station.add_family stations ?_ sum_eq\n  refine Dynamic.Flips.add_sums",
        )
    )
