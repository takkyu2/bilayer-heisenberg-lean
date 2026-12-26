"""Propose the two scales in Bilayer.Adjacent. Lean recomputes all charges."""

import argparse
from pathlib import Path
from scripts.overlap import prices, proposal


def main():
    root = Path(__file__).resolve().parents[1] / "Bilayer" / "Adjacent"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--out", type=Path, default=root)
    args = parser.parse_args()
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    for s in (0, 4):
        ns = "Small6" if s else "Wide6"
        scales = (("Link", 67, 2, 497), ("Edge", 67, 4, 997))
        for name, text in prices(ns, s, proposal(s), scales):
            path = args.out / (name + ".lean")
            text = text.replace("scripts/overlap.py", "scripts/adjacent.py").replace(
                "import Bilayer.Overlap." + ns, "import Bilayer.Adjacent." + ns
            )
            if args.write:
                path.write_text(text)
            if path.read_text() != text:
                raise SystemExit("Mismatch: " + str(path))
            print("matched", path.name)


if __name__ == "__main__":
    main()
