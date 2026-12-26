module

public import Bilayer.LevelFive.Expense.Low

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Function Translation Diagram.Compact Weighted Blend Overlap

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem fee6 : longCost + Weighted.amount (Stamp.reduced units) 6 shortSix ≤ bill := by
  decide +kernel

theorem fee7 : longCost + grouped (Stamp.reduced units) 7 (Blend.carry units 6 shortSix (Wide7.coefficients 7)) ≤ bill := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
