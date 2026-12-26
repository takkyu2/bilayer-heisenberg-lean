"""Orbit representatives for the two twelve-spin tests. Run at the Lake root.

The packets are proposals. The Lean proof checks every balanced configuration,
including stabilizers of negative character.
"""

import argparse
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from scripts.routes import chi

BITS = tuple(sorted(sum(1 << i for i in a) for a in combinations(range(12), 6)))


def permute(i, g):
    """Reflections of the three rows, the four columns and the two layers."""
    if g & 1:
        i = 4 * (2 - i // 4) + i % 4
    return i ^ (3 if g & 2 else 0) ^ (1 if g & 8 else 0)


@lru_cache(None)
def transform(x, g):
    y = sum(((x >> i) & 1) << permute(i, g) for i in range(12))
    return y ^ (4095 if g & 4 else 0)


def colors(full):
    return range(16 if full else 8)


@lru_cache(None)
def route(full, d):
    paths = {}
    reps = []
    for x in BITS:
        steps = colors(full)
        fix = next(
            (g for g in steps if transform(x, g) == x and chi(d, g) == -1), None
        )
        if fix is not None:
            paths[x] = 255, fix
            continue
        g = min(steps, key=lambda k: transform(x, k))
        y = transform(x, g)
        if y == x:
            reps.append(x)
        paths[x] = reps.index(y), g
    assert len(reps) < 255
    return paths, reps


def color(full, d):
    flags = [str(bool(d & (1 << i))).lower() for i in range(4)]
    flags[3] = f"some {flags[3]}" if full else "none"
    return "(" + ",".join(flags) + ")"


def sector(full, d):
    paths, reps = route(full, d)
    path = sum((16 * i + g) << (12 * m) for m, (i, g) in paths.items())
    roots = sum(x << (12 * i) for i, x in enumerate(reps))
    return f"""def map{d} : Route := ⟨{color(full,d)},{len(reps)},
  {hex(path)},
  {hex(roots)}⟩

theorem ready{d} : map{d}.ready := by decide +kernel
"""


def header(full, names):
    imports = "\n".join(f"public import Bilayer.Twelve.{name}" for name in names)
    where = "Slab" if full else "Flat"
    return f"""module

{imports}

@[expose] public section
noncomputable section

namespace Bilayer.Block.Twelve.{where}

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
set_option Elab.async false

"""


def footer(full):
    return "\nend Bilayer.Block.Twelve." + ("Slab" if full else "Flat") + "\n"


def produce(full):
    assert len(BITS) == sum(len(route(full, d)[1]) for d in colors(full))
    return (
        header(full, ["Route"])
        + "\n".join(sector(full, d) for d in colors(full))
        + footer(full)
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--write", action="store_true")
    cli.add_argument("--out", type=Path, default=Path("Bilayer/Twelve"))
    args = cli.parse_args()
    for full, name in [(False, "Flat"), (True, "Slab")]:
        path = args.out / f"{name}Routes.lean"
        data = produce(full)
        if args.write:
            args.out.mkdir(parents=True, exist_ok=True)
            path.write_text(data)
        if data != path.read_text():
            raise ValueError(path)
        print("matched", path, [len(route(full, d)[1]) for d in colors(full)])
