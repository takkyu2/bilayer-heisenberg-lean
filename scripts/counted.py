"""Compare or generate the input rows for the projected gap estimate."""

import argparse
from pathlib import Path
from scripts.slices import proposal, plan, prices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    folder = Path(__file__).resolve().parents[1] / "Bilayer" / "Counted"
    for s in (0, 4):
        ns = "Small6" if s else "Wide6"
        r = proposal(s)
        panels = plan(r, (69, 100, 1, 254))[0]
        for name, text in prices(ns, s, r, panels, [("High", 69, 254)]):
            path = folder / (name + ".lean")
            base = ns + "HighTail"
            text = text.replace(f"import Bilayer.Slices.{base}", f"import Bilayer.Counted.{base}")
            if args.write:
                path.write_text(text)
            if path.read_text() != text:
                raise SystemExit("Mismatch: " + str(path))
            print("matched", path.name)


if __name__ == "__main__":
    main()
