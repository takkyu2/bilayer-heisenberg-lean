module

public import Bilayer.Seventh.Tables.Wide7Base

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Wide7
open Function Translation Compact Weighted

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

/-! The order-six trace is sorted by a non-injective key. All equality
tests that combine coefficients compare complete pair lists. -/

theorem trace6 : eqRows (tidy (layerRows 6 (kernelPlan 7 stock))) (localData 6) = true := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Wide7
