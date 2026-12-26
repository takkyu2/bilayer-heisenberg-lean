"""Assemble residual tests from the sixth-order sources, for the marked estimates."""

import argparse
from pathlib import Path
from scripts.overlap import prices, proposal

SCALES = {
    0: (("PathA", 69, 2, 493), ("PathB", 69, 2, 494)),
    4: (("PathC", 69, 2, 490),),
}


def main():
    root = Path(__file__).resolve().parents[1] / "Bilayer" / "Stamp" / "Residual"
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--out", type=Path, default=root)
    args = parser.parse_args()
    if args.write:
        args.out.mkdir(parents=True, exist_ok=True)
    for s, scales in SCALES.items():
        ns = "Small6" if s else "Wide6"
        for name, text in prices(ns, s, proposal(s), scales):
            path = args.out / (name + ".lean")
            text = text.replace("scripts/overlap.py", "scripts/stamp_scale.py").replace(
                "import Bilayer.Overlap." + ns, "import Bilayer.Stamp.Residual." + ns
            )
            if args.write:
                path.write_text(text)
            if path.read_text() != text:
                raise SystemExit("Mismatch: " + str(path))
            print("matched", path.name)


if __name__ == "__main__":
    main()
