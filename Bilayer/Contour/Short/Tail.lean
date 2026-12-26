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

theorem rest : sumPlan units (reject 6 mask (response' 6 5 localData stock)) ≤ 19447282076 := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Short
