"""Compare exact Lean Gram row budgets on one common ordered list of columns.

Run in the package directory using the same NumPy environment as scripts.triad.
Only proposals live in the output directory. The two Lean proofs separately
check their entire triangles. Equal input columns and final integer lists are
also checked across the two decompositions, without any floating point.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
from time import monotonic


def decode(text):
    import numpy as np
    from scripts.triad import literal
    w, k, b = map(int, re.search(
        r"theorem portions : Dynamic.Triad.Checked (\d+) (\d+) (\d+)", text
    ).groups())
    chunks = {int(j): rows for j, rows in re.findall(
        r"def cols(\d+) : Dynamic.Triad.Columns :=\s*\[([^\]]*)\]", text)}
    ops, coefs = [], []
    for j in range(len(chunks)):
        for line in chunks[j].splitlines():
            a, z = line.strip().rstrip(",")[1:-1].rsplit(",", 1)
            sites = tuple((int(x), int(y), (int(c == "true")-int(x)-int(y)) % 2)
                          for x, y, c in re.findall(r"\(\((-?\d+),(-?\d+)\),(true|false)\)", a))
            if literal(sites) != a:
                raise ValueError(a)
            t = int(z)
            v = [(t >> (w*h)) % (1 << w) - (1 << (w-1)) for h in range(k)]
            if t >> (w*k) or not any(v):
                raise ValueError("bad width or empty vector")
            ops.append(sites)
            coefs.append(v)
    print("source", len(ops), "columns", len(chunks), "blocks", w, k, b, flush=True)
    return ops, np.array(coefs, dtype=np.int64)


def run(folder, name, log):
    # One foreground Lean per call. Use the OS high-water mark per child.
    path = folder / (name+".lean")
    env = dict(os.environ)
    env["LEAN_PATH"] = str(folder)+os.pathsep+env.get("LEAN_PATH", "")
    cmd = ["lean", "-j1", "-DautoImplicit=false", "--root="+str(folder),
           "-o", str(path.with_suffix(".olean")), str(path)]
    with log.open("ab") as f:
        start = monotonic()
        p = subprocess.Popen(cmd, env=env, stdout=f, stderr=f)
        _, status, used = os.wait4(p.pid, 0)
        p.returncode = os.waitstatus_to_exitcode(status)
    print(name, f"{monotonic()-start:.3f}s", f"{used.ru_maxrss/1024:.1f}MiB RSS",
          "exit", p.returncode, flush=True)
    if p.returncode:
        raise subprocess.CalledProcessError(p.returncode, cmd)


def sample(path, count, folder):
    from scripts.triad import factor
    ops, arr = decode(path.read_text())
    if not 0 < count <= len(ops):
        raise ValueError(count)
    folder.mkdir(exist_ok=False, parents=True)
    print("taking final", count, "columns,", count*(count+1)//2, "pairs", flush=True)
    for m in (1400, 300):
        name = "Stride"+str(m)
        code = factor(ops[-count:], arr[-count:], pairs=m)
        print(name, code.count("theorem part"), "blocks", flush=True)
        source = f"""module

public import Bilayer.Triad.Merge

@[expose] public section
noncomputable section
namespace Bilayer.Triad.{name}
open Bilayer.Dynamic
set_option maxRecDepth 800000
set_option maxHeartbeats 0
set_option Elab.async false

{code}end Bilayer.Triad.{name}
"""
        (folder / (name+".lean")).write_text(source)
        run(folder, name, folder / "details.log")
    code = """import Stride1400
import Stride300
open Bilayer.Triad
set_option maxHeartbeats 0
set_option maxRecDepth 800000
example : Stride1400.span0 = Stride300.span0 := by rfl
example : Stride1400.matrixSum = Stride300.matrixSum := by rfl
#print axioms Bilayer.Triad.Stride300.matrix_ok
#print axioms Bilayer.Triad.Stride1400.matrix_ok
"""
    (folder / "Compare.lean").write_text(code)
    run(folder, "Compare", folder / "details.log")


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("source", type=Path)
    cli.add_argument("out", type=Path)
    cli.add_argument("--rows", type=int, default=52)
    args = cli.parse_args()
    sample(args.source, args.rows, args.out)
