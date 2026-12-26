#!/bin/sh
# Optional. The kernel proofs use the Lean files in this directory directly.
# Run only in a spare checkout, away from any ongoing proof build.
set -eu
cd "$(dirname "$0")/.."
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B -m scripts.iris Left
python3 -B -m scripts.iris Right
for task in grid mix station derivative trace area charge receipt tally; do
  python3 -B -m "scripts.iris_$task"
done
