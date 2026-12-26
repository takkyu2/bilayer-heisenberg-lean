"""Reconstruct the Iris proof tables away from all active Lake outputs.

Run from the project root with python3 -B -m scripts.check_iris_sources.
Only the three saved witnesses, the fixed prices, and the in-plane atlas
are inputs. Nothing from the active Iris sources is used until comparison.
"""
from collections import Counter
from filecmp import cmp
from hashlib import sha256
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory
import platform

import numpy as np


def main():
    root = Path(__file__).resolve().parents[1]
    temp = root / ".lake" / "tmp"
    temp.mkdir(exist_ok=True, parents=True)
    print("Python", platform.python_version(), "NumPy", np.__version__, flush=True)
    with TemporaryDirectory(prefix="iris-sources-", dir=temp) as work:
        stage = Path(work)
        (stage / "scripts").mkdir()
        # Explicit inputs also work in a directory with unrelated exploration scripts.
        generators = (
            "iris.py", "iris_area.py", "iris_balance.py", "iris_charge.py",
            "iris_derivative.py", "iris_grid.py", "iris_mix.py", "iris_receipt.py",
            "iris_station.py", "iris_tally.py", "iris_trace.py", "generate_iris.sh",
        )
        for name in generators:
            copyfile(root / "scripts" / name, stage / "scripts" / name)
        for part in ("inputs/IrisStart.npz", "inputs/IrisEnd.npz",
                     "inputs/IrisLabels.txt", "docs/layer-coefficients.txt"):
            (stage / part).parent.mkdir(exist_ok=True)
            copyfile(root / part, stage / part)
            print(sha256((stage / part).read_bytes()).hexdigest(), part, flush=True)
        (stage / "Single/XXZ").mkdir(parents=True)
        (stage / "Single/XXZ/Atlas").symlink_to(root / "Single/XXZ/Atlas", target_is_directory=True)
        run(["sh", "scripts/generate_iris.sh"], cwd=stage, check=True)
        iris = Path("Bilayer/Iris")
        expected = {p.relative_to(root) for p in (root / iris).rglob("*.lean")}
        for name in ("Close.lean", "Control.lean"):
            expected.remove(iris / name)  # handwritten assembly and control
        actual = {p.relative_to(stage) for p in (stage / iris).rglob("*.lean")}
        if not actual or actual != expected:
            raise RuntimeError(f"missing: {sorted(expected-actual)}, extra: {sorted(actual-expected)}")
        diffs = [str(p) for p in sorted(expected) if not cmp(stage / p, root / p, shallow=False)]
        if diffs:
            raise RuntimeError(f"{len(diffs)} differing files, first ten: {diffs[:10]}")
        for name, n in sorted(Counter(p.parent.name for p in expected).items()):
            print(name, n)
        print("Identical generated Lean sources", len(actual))


if __name__ == "__main__":
    main()
