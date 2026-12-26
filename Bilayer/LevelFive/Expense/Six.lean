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

theorem separated : Loops.splitCheck units 6 (combineRows units Wide7.coefficients 6) shortSix longCost = true := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
