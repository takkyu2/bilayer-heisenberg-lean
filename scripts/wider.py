"""Propose the wider radial filters of Bilayer.Signal. Polarities of the
cubic coefficient may differ. The Lean cover checks all real frequencies.
"""

import argparse
from pathlib import Path
from scripts.dual import (
    propose,
    price_lp,
    knot,
    split_row,
    factor,
    generate,
    cover,
    frequencies,
    np,
)

nodes = [
    [140, 14, 22, 1],
    [138, 14, 23, 1],
    [144, 14, 20, 1],
    [146, 14, 20, 1],
    [158, 14, 19, 1],
    [183, 14, 16, 1],
    [212, 14, 16, 1],
    [1562, 14, 18, 2],
    [1581, 14, 16, 2],
    [1603, 14, 18, 2],
    [1616, 13, 18, 2],
    [1618, 13, 20, 2],
]


def wider(j, n=14, d=20, index=1):
    e, t = (66081235, 9237784) if j < 1000 else (56429911, 20424075)
    g = j / 1000
    p = propose(
        g,
        n=n,
        binding=(e + t * g) / 10**8,
        F=frequencies((1, 1) if index == 1 else (2, 1), (3, 2), (3, 2)),
    )
    z = np.linspace(-1.000003, 1.000016, 3001)
    b = min(
        np.polynomial.polynomial.polyval(z, p.polys[3][0] + s * p.polys[3][1]).min()
        for s in [-1, 1]
    )
    p.polys[3][0, 0] += max(0, 1e-7 - b)
    l = price_lp(p, n=d, points=801, extra=True, flex=True)
    for slack in [2e-6, 5e-6, 1e-5, 2e-5, 4e-5]:
        try:
            a = knot(l, slack=slack)
            r = split_row(a.q, True, flex=True)[1]
            u = split_row(a.q, False, flex=True)[1]
            for c in a.data.values():
                for h in range(8):
                    factor(c, h)
            print(
                "wider",
                j,
                n,
                d,
                index,
                slack,
                len(r),
                len(u),
                cover(a, a, trial=(e, t), verbose=False),
                flush=True,
            )
            return a
        except ArithmeticError:
            pass
    raise ValueError(j)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("which", type=int, nargs="*")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for j, n, d, index in nodes:
        if args.which and j not in args.which:
            continue
        f = Path(f"Bilayer/Signal/W{j}.lean")
        b = generate(wider(j, n, d, index), flex=True)
        if args.write:
            f.write_text(b)
        if b != f.read_text():
            raise RuntimeError(f"new witness differs at {j}")
        print(f, "OK")
