"""Check the 6th order tables in bounded batches on a memory-limited machine.

Run at the project root. Each batch uses Lake's normal .olean cache.
The theorem statements and their proofs do not depend on this scheduling.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess


def batches(width):
    base = [s + "6" for s in ("Small", "Wide")]
    yield [s + "Base" for s in base]
    yield [s + kind for s in base for kind in ("Layout", "EarlyTail", "ClearTail")]
    files = {p.stem: p for p in Path("Bilayer/Slices").glob("*6Group*.lean")}
    pending = {}
    for name, path in files.items():
        imports = re.findall(r"^public import Bilayer\.Slices\.(\w+)", path.read_text(), re.M)
        pending[name] = set(imports) & files.keys()
    while pending:
        ready = [s for s, dependencies in pending.items() if not dependencies & pending.keys()]
        if not ready:
            raise ValueError("Cycle of group imports")
        ready.sort(key=lambda s: (-files[s].stat().st_size, s))
        batch = ready[:width]
        yield batch
        for s in batch:
            del pending[s]
    yield [s + "Sums" for s in base]
    yield [s + kind + "Price" for s in base for kind in ("Early", "Clear")]
    yield ["Six"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    for batch in batches(args.jobs):
        for k in range(0, len(batch), args.jobs):
            names = ["Bilayer.Slices." + s for s in batch[k : k + args.jobs]]
            print("Checking", *names, flush=True)
            subprocess.run(["lake", "build", *names], check=True, env=env)


if __name__ == "__main__":
    main()
