module

public import Bilayer.Contour.Expense.Table
public import Bilayer.Overlap.Response

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace Contour
open Wide7 (added)

open Overlap

theorem sizes : budget units 7 (xs added) ≤ firstBill ∧ budget units 7 (ws added) ≤ jointBill ∧
    sumPlan units (xs (added.take 1)) + budget units 7 (xs added.tail) ≤ firstBill := by
  decide +kernel

end Contour

end Bilayer.Triplet.Cluster.Diagram.Slices
