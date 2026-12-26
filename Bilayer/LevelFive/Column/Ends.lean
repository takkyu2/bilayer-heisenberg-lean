module

public import Bilayer.Seventh.Fee.Swap
public import Bilayer.Seventh.Points
public import Bilayer.LevelFive.Column.Init

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {s : Weighted.Units} {X Y Z H : Plan}

namespace LevelFive
open Long (pos' neg')
open Slices.Wide7

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem same_sides :
    prices measure (fresh 7 (xs stock)) = prices measure (fresh 7 (ys stock)) := by
  decide +kernel

theorem same_remainder : sumPlan measure (later 5 neg') = sumPlan measure (later 5 pos') :=
  both_prices nearPairs 7 6 5 localData stock same_sides

theorem pos6 : sumPlan measure (later 5 pos') ≤ tailCap := by decide +kernel

theorem neg6 : sumPlan measure (later 5 neg') ≤ tailCap := same_remainder.trans_le pos6

end LevelFive

end Bilayer.Triplet.Cluster.Stamp
