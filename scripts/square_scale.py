"""Regenerate the residual costs on the four-by-four torus at g = 61/12."""

import argparse
from pathlib import Path
from scripts.overlap import prices, proposal

SCALES = {4: (("PathD", 69, 2, 488),)}


def main():
    root = Path(__file__).resolve().parents[1] / "Bilayer" / "Seventh" / "BoxFour"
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
            text = text.replace("scripts/overlap.py", "scripts/square_scale.py").replace(
                "import Bilayer.Overlap." + ns, "import Bilayer.Seventh.BoxFour." + ns
            )
            if args.write:
                path.write_text(text)
            if path.read_text() != text:
                raise SystemExit("Mismatch: " + str(path))
            print("matched", path.name)


if __name__ == "__main__":
    main()
