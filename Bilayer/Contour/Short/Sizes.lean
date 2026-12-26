module

public import Bilayer.Contour.Short.Unit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Short
open Function Translation Compact Weighted Overlap

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sizes : budget units 6 (xs added) ≤ 73506126485 ∧ budget units 6 (ws added) ≤ 5061944499 ∧
    sumPlan units (xs (added.take 1)) + budget units 6 (xs added.tail) ≤ 73506126485 := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Short
