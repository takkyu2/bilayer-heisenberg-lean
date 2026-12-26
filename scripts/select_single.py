"""Select the Lean import closure of the two single-layer results.

For maintainers only. The checkout shipped with this project is sufficient
to build. 'source' is the original tree and 'generated' its restored tables.
"""
from pathlib import Path
from shutil import copyfile
import re
import argparse


def select(source, generated, output):
    pending = ["XXZ.Atlas.Credit", "XXZ.AtlasEnergy", "XXZ.BandsTransfer"]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if not name.startswith(("XXZ.", "XY.")):
            raise ValueError("Unexpected import " + name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        out = output / rel
        out.parent.mkdir(exist_ok=True, parents=True)
        if name.startswith("XXZ.Sheet.Gram."):
            same = name.replace("XXZ.Sheet.", "Bilayer.")
            out.write_text("module\n\npublic import Mathlib\npublic import " + same + "\n")
            continue
        path = source / rel
        if not path.is_file():
            path = generated / rel
        if name == "XXZ.AtlasEnergy":
            text = path.read_text().replace(
                "public import XXZ.StripSecant",
                "-- Only the isotropic line is used here.\npublic import XXZ.SheetData.PlaneLower",
            )
            out.write_text(text)
            path = out
        with path.open() as f:
            for line in f:
                if line.strip() in ("", "module") or line.startswith("--"):
                    continue
                m = re.match(r"(?:public )?import (\S+)", line)
                if m:
                    if not m[1].startswith("Mathlib"):
                        pending.append(m[1])
                elif line.startswith(("@[expose]", "namespace ", "noncomputable ", "open ")):
                    break
        if path != out and not out.exists():
            copyfile(path, out)
    print("modules", len(seen))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("generated", type=Path)
    p.add_argument("--out", type=Path, default=Path("Single"))
    args = p.parse_args()
    select(args.source, args.generated, args.out)
