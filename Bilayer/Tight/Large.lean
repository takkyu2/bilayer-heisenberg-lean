module

public import Bilayer.Diagram.Three

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Verification of the residual at the larger inverse coupling -/

set_option maxRecDepth 120000
set_option maxHeartbeats 30000000

namespace Bulk3

theorem valid277 : (within 3 sourceData && ready chart 277 sourceData) = true := by
  decide +kernel

theorem cost277 : errorFee chart 277 3 sourceData ≤ 3039600000000 := by
  decide +kernel

end Bulk3

end Bilayer.Triplet.Cluster.Diagram
