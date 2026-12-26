#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p .lake/tmp
export LEAN_NUM_THREADS=1 TMPDIR="$PWD/.lake/tmp"
lean --version
# Prebuild large tables in bounded batches on the first checkout. The
# unconditional Lake run below verifies all dependencies even on a warm cache.
if [ ! -f .lake/build/lib/lean/XXZ/Atlas/Credit.olean ] ||
   [ ! -f .lake/build/lib/lean/XXZ/AtlasEnergy.olean ]; then
  python3 -B -m scripts.build_single --jobs "${SINGLE_JOBS:-8}" --gib "${SINGLE_GIB:-78}"
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Slices/Wide6Sums.olean ]; then
  python3 -B -m scripts.build_groups --jobs "${BILAYER_JOBS:-8}"
fi
# Each direction of the highest Abel sum takes over 60 GiB on Linux.
# Keep the targets apart even on a partial rebuild.
lake build Bilayer.Stamp.WindPosFive
lake build Bilayer.Stamp.Rear.WindNegFive
# Limit concurrent 12-spin expansions, then limit the witness matrices.
if [ ! -f .lake/build/lib/lean/Bilayer/Twelve/Complete.olean ]; then
  LEAN_NUM_THREADS=2 lake build Bilayer.Ladder.Data.RailsLower
  LEAN_NUM_THREADS=2 lake build Bilayer.Ladder.Data.SpurLower
  LEAN_NUM_THREADS=2 lake build Bilayer.Twelve.SlabDeck Bilayer.Twelve.FlatDeck
  for i in 0 4 8 12
  do
    LEAN_NUM_THREADS=4 lake build "Bilayer.Twelve.SlabImage$i" "Bilayer.Twelve.SlabImage$((i+1))" \
      "Bilayer.Twelve.SlabImage$((i+2))" "Bilayer.Twelve.SlabImage$((i+3))"
  done
  for i in 0 3
  do
    LEAN_NUM_THREADS=3 lake build "Bilayer.Twelve.FlatImage$i" "Bilayer.Twelve.FlatImage$((i+1))" \
      "Bilayer.Twelve.FlatImage$((i+2))"
  done
  LEAN_NUM_THREADS=2 lake build Bilayer.Twelve.FlatImage6 Bilayer.Twelve.FlatImage7
  LEAN_NUM_THREADS=3 lake build Bilayer.Twelve.High.SlabW1661 Bilayer.Twelve.High.SlabW1766 \
    Bilayer.Twelve.High.SlabW1786
  LEAN_NUM_THREADS=2 lake build Bilayer.Twelve.High.SlabW1798 Bilayer.Twelve.High.SlabW1800
  for group in "25 26" "27 29" "33 38" "51"
  do
    set --
    for j in $group
    do
      set -- "$@" "Bilayer.Twelve.Low.FlatW$j"
    done
    LEAN_NUM_THREADS=2 lake build "$@"
  done
  lake build Bilayer.Twelve.Complete
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Flips/Complete.olean ]; then
  LEAN_NUM_THREADS=2 lake build Bilayer.Flips.High.SlabW1775 Bilayer.Flips.High.SlabW1800
  LEAN_NUM_THREADS=2 lake build Bilayer.Flips.High.SlabW1811 Bilayer.Flips.Low.FlatW24
  lake build Bilayer.Flips.Complete
fi
# Seventh-order coefficients and the two long column evaluations.
if [ ! -f .lake/build/lib/lean/Bilayer/Seventh/Tables/Wide7Sums.olean ]; then
  python3 -B -m scripts.build_seventh --jobs "${SEVENTH_JOBS:-6}"
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Seventh/Full.olean ]; then
  lake build Bilayer.Seventh.Trace
  lake build Bilayer.Seventh.TableJoin
  lake build Bilayer.Seventh.Expense.All
  lake build Bilayer.Seventh.Join
  lake build Bilayer.Seventh.Forward.LongPosFive
  lake build Bilayer.Seventh.Reverse.LongNegFive
  lake build Bilayer.Seventh.Sew
  lake build Bilayer.Seventh.Full
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Triad/Complete.olean ]; then
  lake build Bilayer.Triad.Low
  LEAN_NUM_THREADS=2 lake build Bilayer.Triad.High.SlabW1801 Bilayer.Triad.High.SlabW1830
  LEAN_NUM_THREADS=2 lake build Bilayer.Triad.High.SlabW1814 Bilayer.Triad.High.SlabW1821
  lake build Bilayer.Triad.Complete
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Triad/Wider.olean ]; then
  for j in 1822 1831 1845
  do
    lake build "Bilayer.Triad.High.SlabW$j"
  done
  lake build Bilayer.Triad.Wider
fi
lake build Bilayer.Ladder.Data.RidgeLower
lake build Bilayer.Pole.Surface Bilayer.Pole.Board
if [ ! -f .lake/build/lib/lean/Bilayer/Triad/Lower.olean ]; then
  lake build Bilayer.Triad.Low.FlatW28
  lake build Bilayer.Triad.Low.FlatW30
  lake build Bilayer.Triad.Lower
fi
lake build Bilayer.Six.Joint Bilayer.Six.Bound Bilayer.Six.Tilted
if [ ! -f .lake/build/lib/lean/Bilayer/Triad/Ridge.olean ] || [ ! -f .lake/build/lib/lean/Bilayer/Triad/Inner.olean ]; then
  for j in 1840 1851 1856 1774 1790
  do
    lake build "Bilayer.Triad.High.SlabW$j"
  done
  lake build Bilayer.Triad.Ridge Bilayer.Triad.Inner
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Paired/Four/Final.olean ]; then
  lake build Bilayer.Paired.Four.PosFive
  lake build Bilayer.Paired.Four.NegFive
  lake build Bilayer.Paired.Four.Final
fi
if [ ! -f .lake/build/lib/lean/Bilayer/LevelFive/Four/Final.olean ]; then
  lake build Bilayer.LevelFive.Four.Bind
  lake build Bilayer.LevelFive.Four.PosFive
  lake build Bilayer.LevelFive.Four.NegFive
  lake build Bilayer.LevelFive.Four.Final
fi
# The initial grouping is shared by three denominators. Keep the largest
# kernel reductions in different invocations, including on a fresh checkout.
if [ ! -f .lake/build/lib/lean/Bilayer/Paired/Full.olean ]; then
  for a in Contour Paired
  do
    lake build "Bilayer.$a.Expense.All"
    if [ "$a" = Paired ]; then lake build Bilayer.Paired.Expense.Complete; fi
    lake build "Bilayer.$a.Join"
    for b in Reverse Forward
    do
      lake build "Bilayer.$a.$b.Proofs.Wiring"
      lake build "Bilayer.$a.$b.All"
    done
  done
  lake build Bilayer.Paired.Column.Ends
  lake build Bilayer.Paired.Full
fi
if [ ! -f .lake/build/lib/lean/Bilayer/LevelFive/Column/Sew.olean ]; then
  lake build Bilayer.LevelFive.Reverse.All
  lake build Bilayer.LevelFive.Forward.All
  lake build Bilayer.LevelFive.Column.Ends
  lake build Bilayer.LevelFive.Column.Sew
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Triad/Wings.olean ]; then
  for j in 22 23 24 25 27
  do
    lake build "Bilayer.Triad.Low.FlatW$j"
  done
  lake build Bilayer.Triad.Wings
fi
lake build Bilayer.Triad.Thick
if [ ! -f .lake/build/lib/lean/Bilayer/Triad/Tilt.olean ]; then
  lake build Bilayer.Triad.Low.FlatW29
  lake build Bilayer.Triad.Low.FlatW32
  lake build Bilayer.Triad.Tilt
fi
if [ ! -f .lake/build/lib/lean/Bilayer/Contour/Full.olean ]; then
  lake build Bilayer.Contour.Column.Ends
  lake build Bilayer.Contour.Full
fi
lake build Bilayer.Six.Axial
lake build Bilayer.Layer.Reduced
if [ ! -f .lake/build/lib/lean/Bilayer/LevelFive/Full.olean ]; then
  lake build Bilayer.LevelFive.Expense.All
  lake build Bilayer.LevelFive.Expense.Local
  lake build Bilayer.LevelFive.Expense.Complete
  lake build Bilayer.LevelFive.Full
fi
lake build Bilayer.Reduction.Intervals
lake build Bilayer.Taper.Head Bilayer.Taper.Narrow
lake build Bilayer.Below.Four.Final
if [ ! -f .lake/build/lib/lean/Bilayer/Below/Full.olean ]; then
  for part in Forward.All Reverse.All Column.Sew Expense.All9 Expense.Join Expense.Local Expense.Complete9
  do
    lake build "Bilayer.Below.$part"
  done
fi
lake build Bilayer.Below.Full
# The same physical operators are evaluated at the two formal endpoints.
# Block the largest Gram tables on a fresh build. On any cache state Lake
# still checks every import of Iris.Close and of the two public roots.
if [ ! -f .lake/build/lib/lean/Bilayer/Iris/Close.olean ]; then
  for side in Left Right; do
    if [ ! -f ".lake/build/lib/lean/Bilayer/Iris/$side/Full.olean" ]; then
      python3 -B -m scripts.build_iris --side "$side" --jobs "${BILAYER_JOBS:-6}" --gib 73
    fi
  done
  if [ ! -f .lake/build/lib/lean/Bilayer/Iris/Mix/Full.olean ]; then
    python3 -B -m scripts.build_mix --jobs "${BILAYER_JOBS:-6}" --gib 73
  fi
  lake build Bilayer.Iris.Station.Full
  lake build Bilayer.Iris.Trace.Identified
  lake build Bilayer.Iris.Start.Final
  lake build Bilayer.Iris.End.Final
fi
lake build Bilayer.Iris.Close
lake build
lake env lean -j1 -DautoImplicit=false Check.lean
