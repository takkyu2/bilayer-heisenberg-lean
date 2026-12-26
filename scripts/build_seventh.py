"""Bound memory usage while checking the two largest signed residuals.

The group proof modules can be built in any topological order.  Run from
the project root, e.g. python3 -B -m scripts.build_seventh --jobs 6.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess

ROOT = "Bilayer.Seventh.Tables"


def batches(width):
    files = {
        p.stem: p
        for p in Path(ROOT.replace(".", "/")).glob("Wide7Group*.lean")
    }
    if not files:
        raise ValueError("No group witnesses")
    pending = {}
    for name, path in files.items():
        imports = re.findall(r"^public import Bilayer\.Seventh\.Tables\.(\w+)", path.read_text(), re.M)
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
    yield ["Wide7Sums"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=6)
    parser.add_argument("--resume", type=int, default=1)
    parser.add_argument("--plan", action="store_true")
    args = parser.parse_args()
    if args.jobs < 1 or args.resume < 1:
        parser.error("--jobs and --resume must be positive")
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    groups = list(batches(args.jobs))
    if args.resume > len(groups):
        parser.error("No such batch")
    for i, batch in enumerate(groups, 1):
        if i < args.resume:
            continue
        names = [ROOT + "." + s for s in batch]
        print(f"Checking {i}/{len(groups)}", *names, flush=True)
        if not args.plan:
            subprocess.run(["lake", "build", *names], check=True, env=env)
            print(f"Passed {i}/{len(groups)}", flush=True)


if __name__ == "__main__":
    main()
