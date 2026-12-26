"""Ten-spin symmetry data for the Lean checker.
The phase bits indicate odd parity under the two spatial generators
and global spin inversion. All witnesses are checked in Block.Route.
"""

from itertools import combinations
from pathlib import Path

basis = sorted(sum(1 << i for i in w) for w in combinations(range(10), 5))


def transform(x, g):
    if g & 1:
        x = ((x & 341) << 1) | ((x & 682) >> 1)
    if g & 2:
        x = (x & 63) | ((x & 192) << 2) | ((x & 768) >> 2)
    return (x ^ 1023) if g & 4 else x


def chi(d, g):
    return (-1) ** ((d & g).bit_count())


def route(d):
    paths = {}
    reps = []
    for m in basis:
        g = next(
            (g for g in range(8) if transform(m, g) == m and chi(d, g) == -1), None
        )
        if g is not None:
            paths[m] = (63, g)
        else:
            g = min(range(8), key=lambda k: transform(m, k))
            x = transform(m, g)
            if x == m:
                reps.append(x)
            paths[m] = (reps.index(x), g)
    return paths, reps


def color(d):
    return "(" + ",".join(str(bool(d >> i & 1)).lower() for i in range(3)) + ")"


def rr(d):
    paths, reps = route(d)
    path = sum((8 * i + g) << (9 * m) for m, (i, g) in paths.items())
    roots = sum(x << (10 * i) for i, x in enumerate(reps))
    return f"""def map{d} : Route := ⟨{color(d)},{len(reps)},
  {hex(path)},
  {hex(roots)}⟩

theorem ready{d} : map{d}.ready := by decide +kernel
"""


def lean_maps():
    return (
        """module

public import Bilayer.Block.Route

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! Representatives of the balanced configurations, with stabilizer checks. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

"""
        + "\n".join(rr(d) for d in range(8))
        + "\n\nend Bilayer.Block\n"
    )


if __name__ == "__main__":
    Path("Bilayer/Block/Maps.lean").write_text(lean_maps())
