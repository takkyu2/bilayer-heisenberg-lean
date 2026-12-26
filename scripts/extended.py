"""Rebuild quintic certificates with all disjoint pairs of exchanges."""

from scripts.quintic import find, generate, trial, cover, patches
from scripts.wide import words, plane10
from pathlib import Path
import argparse


patches["plane"] = tuple(plane10)


def candidate(j):
    return find(j, words=words, patch="arm plane" if j < 1000 else "arm star")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("nodes", type=int, nargs="+")
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Wide"))
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    previous = None
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    for j in args.nodes:
        a = candidate(j)
        if previous and previous.ref < j and trial(previous.ref) == trial(j):
            print(
                "interval",
                previous.ref,
                j,
                cover(previous, a, trial=trial(j), degree=4, verbose=False),
                flush=True,
            )
        previous = a
        path = args.out / f"W{j}.lean"
        text = generate(a, words, wide=True)
        if args.write:
            path.write_text(text)
        if text != path.read_text():
            raise RuntimeError(f"new witness differs at {j}")
        print("matched", path, flush=True)
