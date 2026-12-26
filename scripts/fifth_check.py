"""Independent numerical comparison of the fifth moment after Pauli expansion.

Run the Lean generator and redirect its stdout first. No result here is used
as a premise of any Lean theorem. We compare the dyadic Pauli expansion at
six integer values of g, keeping rational coefficients after the color sums.
"""
from itertools import permutations, product
from fractions import Fraction
from pathlib import Path
from collections import defaultdict
from functools import lru_cache
import argparse

from scripts import moments as m


@lru_cache(maxsize=200000)
def match6(*six):
    edges = [six[:2], six[2:4], six[4:]]

    def classify(a, b, c, d, e, f):
        sites = [m.delta(a, p) for p in (b, c, d, e, f)]

        def axis(row):
            if next((v for v in row if v), 0) < 0:
                row = tuple(-x for x in row)
            i, j, k, l, t = map(m.zig, row)
            return m.pair(m.pair(i, j), m.pair(k, m.pair(l, t))), row

        x, y, z = zip(*sites)
        x, y = sorted([axis(x), axis(y)], reverse=True)
        a, b, c, d, e = [m.addr(p) for p in zip(x[1], y[1], z)]
        return m.pair(m.pair(a, b), m.pair(c, m.pair(d, e)))

    return min(
        classify(*sum([edges[i][::1-2*t] for i, t in zip(order, bits)], ()))
        for order in permutations(range(3))
        for bits in product((0, 1), repeat=3)
    )


def coefficients(g, x, y):
    terms = m.mom(g, (x, y, 0), 5)
    out = defaultdict(Fraction)
    for k, v in m.scalar_words({w: v for w, v in terms.items() if len(w) <= 4}).items():
        out[2*k] += v
    for w, v in terms.items():
        if len(w) != 6 or not v.real:
            continue
        colors = [[p for p, i in w if i == k] for k in (1, 2, 3)]
        if list(map(len, colors)) == [2, 2, 2]:
            # A specific disjoint pairing is isolated by the XXYYZZ pattern.
            # The fully contracted scalar sums over six color assignments.
            out[2*match6(*sum(colors, []))+1] += Fraction(v.real)/6
    return {k: v * 6912 * (-1)**(x+y) for k, v in out.items() if v}


def check(path, limit):
    rows = path.read_text().splitlines()
    tested = 0
    for i, row in enumerate(rows):
        if not row.startswith("entry "):
            continue
        x, y, total, size = map(int, row.split()[1:])
        if i + size >= len(rows) and limit:
            break
        values = [tuple(map(int, line.split())) for line in rows[i+1:i+size+1]]
        assert len(values) == size and all(0 <= k <= 5 for t, k, v in values)
        print("entry", x, y, "uncollected", total, "collected", size, flush=True)
        for g in range(6):
            got = defaultdict(int)
            for t, k, v in values:
                got[t] += v * g**k
            ref = coefficients(g, x, y)
            diff = {k: got[k] - ref.get(k, 0) for k in set(got) | set(ref)
                    if got[k] != ref.get(k, 0)}
            print("g", g, "nonzero", len(ref), "mismatches", len(diff), flush=True)
            if diff:
                print(sorted(diff.items())[:8])
                raise ValueError((x, y, g))
        tested += 1
        if limit == tested:
            break
    assert tested and (not limit or limit == tested)
    print("verified samples", tested)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("path", type=Path)
    p.add_argument("--limit", type=int, default=0)
    args = p.parse_args()
    check(args.path, args.limit)
