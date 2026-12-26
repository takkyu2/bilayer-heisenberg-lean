"""Repackage the two candidate lists exported by ContourProposals.lean."""

import argparse
from pathlib import Path


def render(path, name):
    rows = [int(r) for r in path.read_text().splitlines()]
    text = f"""module

public import Bilayer.Contour.Column.Init

@[expose] public section
noncomputable section

namespace Bilayer.Triplet.Cluster.Stamp.Contour.{name}
open Diagram Diagram.Compact

/-! Candidate rows. Prefix.lean proves that none are missing. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
"""
    keys = []
    for k in range(0, len(rows), 300):
        code = ",\n  ".join(map(str, rows[k:k + 300]))
        keys.append(f"part{k}")
        text += f"\ndef part{k} : Rows := (bundle 0 [\n  {code}]).rows\n"
    text += "\ndef rows : Rows :=\n  " + " ++\n  ".join(keys)
    return text + f"\n\nend Bilayer.Triplet.Cluster.Stamp.Contour.{name}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("--out", type=Path, default=Path("Bilayer/Contour"))
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--paired", action="store_true")
    group.add_argument("--five", action="store_true")
    group.add_argument("--below", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name in ("Forward", "Reverse"):
        text = render(args.source / (name + ".txt"), name)
        if args.paired:
            text = text.replace("Bilayer.Contour.Column.Init", "Bilayer.Paired.Column.Init")
            text = text.replace("Stamp.Contour.", "Stamp.Paired.")
        if args.five:
            text = text.replace("Bilayer.Contour.Column.Init", "Bilayer.LevelFive.Column.Init")
            text = text.replace("Stamp.Contour.", "Stamp.LevelFive.")
        if args.below:
            text = text.replace("Bilayer.Contour.Column.Init", "Bilayer.Below.Column.Init")
            text = text.replace("Stamp.Contour.", "Stamp.Below.")
        file = args.out / name / "Rows.lean"
        if args.write:
            file.parent.mkdir(exist_ok=True, parents=True)
            file.write_text(text)
        if file.read_text() != text:
            raise ValueError("Different witness: " + str(file))
        print("matched", file)


if __name__ == "__main__":
    main()
