# Verification and Reproduction Record

This document records the pinned toolchain, exact verification logs, source
digests, and reproduction instructions for the standalone formalization.

## 1. Pinned toolchain and dependencies

Exact versions recorded during verification in
[`docs/verification/versions.log`](verification/versions.log):

* **Lean:** `leanprover/lean4:v4.36.0` (`Lean version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release`)
* **Lake:** `5.0.0-src+611c117`
* **Mathlib:** `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 0 tracked changes)
* **Transitive dependencies (all verified with 0 tracked changes):**
  `batteries` (`b4b25a38`), `Qq` (`ff055a2f`), `aesop` (`66ff77cf`),
  `proofwidgets` (`2f0f3520`), `importGraph` (`8370c640`),
  `LeanSearchClient` (`4fb58e74`), `plausible` (`054b228c`),
  `Cli` (`50810f72`), pinned in [`lake-manifest.json`](../lake-manifest.json).

## 2. Recorded kernel verification

The complete build and independent audit were executed on x86-64 Linux via
[`scripts/verify.sh`](../scripts/verify.sh), with outputs archived in
[`docs/verification/verification.log`](verification/verification.log):

* **Lake build:** `Build completed successfully (40099 jobs).`
* **Standalone audit:** `lake env lean -j1 -DautoImplicit=false Check.lean`
* **Transitive axiom audit:**
  `Checked 205432 declarations from 10923 project modules and project namespaces against the axiom allowlist`
* **Allowed axioms only:** every checked declaration depends exclusively on
  `[propext, Classical.choice, Quot.sound]`, with **0** `sorry` placeholders,
  **0** custom axioms, and **0** `native_decide` uses anywhere in the repository.

### Source footprint and Lean SHA-256 digest

* **Lean source files:** **10,941** `.lean` files
  (3 root files [`Spec.lean`](../Spec.lean), [`Solution.lean`](../Solution.lean),
  [`Check.lean`](../Check.lean); 7,692 files under `Bilayer/`; 3,229 files under
  `Single/`; and 17 optional diagnostic scripts under `scripts/`).
* **Project modules audited by `Check.lean`:** **10,923** modules
  (`Spec.lean`, `Solution.lean`, all 7,692 modules in `Bilayer/`, and all 3,229
  modules in `Single/`).
* **Lean source size:** **807,807,372 bytes** (770.39 MiB), **5,507,765 lines**.
* **Largest single file:** `Bilayer/Twelve/FlatImage0.lean`
  (12,971,520 bytes = 12.37 MiB; well below GitHub's 100 MiB file limit).
* **Per-file Lean manifest:** [`docs/verification/lean.sha256`](verification/lean.sha256).
* **Aggregate `Lean SHA256`** (SHA-256 of `docs/verification/lean.sha256`):
  `f88b9e5207ccceebc23961d7862cb62a2c2eb91133d6367fae8991f141f3cee7`.

### Why this formalization is not submitted to the Palomar Registry

This repository bundles all generated certificate modules directly so that a
standard `lake build` is completely self-contained. Its uncompressed checkout
size (11,043 files, 780.00 MiB) exceeds the 500 MiB Palomar public checkout
cap, and individual kernel reductions in the fifth-order two-way column sums
(`Bilayer.Stamp.WindPosFive`, `Bilayer.Stamp.Rear.WindNegFive`) exceed 60 GiB
RAM on Linux, above the 32 GiB cgroup limit of standard Palomar runners. All
theorems are therefore verified by Lean's standard 4.36.0 kernel and archived
on GitHub and Zenodo.

## 3. Reproducing the verification

On a Linux x86-64 host with Elan, Git, Python 3, and at least ~80 GiB RAM (the
largest single-process table builds exceed 60 GiB):

```sh
lake exe cache get
sh scripts/verify.sh
```

Notes on [`scripts/verify.sh`](../scripts/verify.sh):

1. On a fresh checkout, the script uses Python 3 standard-library schedulers
   (`scripts/build_single.py`, `scripts/build_groups.py`,
   `scripts/build_seventh.py`, `scripts/build_iris.py`, `scripts/build_mix.py`)
   to avoid running memory-heavy tables simultaneously. Concurrency and memory
   budgets can be adjusted via `SINGLE_JOBS`, `SINGLE_GIB`, `BILAYER_JOBS`, and
   `SEVENTH_JOBS`.
2. After the scheduled stages, `scripts/verify.sh` unconditionally executes
   `lake build` (checking the default targets `Solution` and `Check`) and
   `lake env lean -j1 -DautoImplicit=false Check.lean`.
3. Every `.lean` certificate file is checked directly inside the Lean kernel;
   neither the `.npz`/`.txt` files in [`inputs/`](../inputs/) nor the optional
   Python/Lean proposal scripts in [`scripts/`](../scripts/) are read or
   trusted by the proof.
4. To independently verify that the generated weak-coupling certificate tables
   under `Bilayer/Iris/` are deterministically reproduced from
   [`inputs/IrisStart.npz`](../inputs/IrisStart.npz),
   [`inputs/IrisEnd.npz`](../inputs/IrisEnd.npz),
   [`inputs/IrisLabels.txt`](../inputs/IrisLabels.txt), and
   [`docs/layer-coefficients.txt`](layer-coefficients.txt) (requiring Python 3
   and NumPy), run:

```sh
python3 -B -m scripts.check_iris_sources
```
