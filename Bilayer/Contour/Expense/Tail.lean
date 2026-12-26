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
open Wide7 (mask stock localData)

open Overlap

theorem rest : sumPlan units (reject 7 mask (response' 7 6 localData stock)) ≤ restBill := by
  decide +kernel

end Contour

end Bilayer.Triplet.Cluster.Diagram.Slices
