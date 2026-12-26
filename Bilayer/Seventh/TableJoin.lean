module

public import Bilayer.Seventh.Trace
public import Bilayer.Seventh.Tables.Wide7Old

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Wide7
open Function Translation Compact Weighted

theorem recovered : LocalMatch 6 localData (kernelPlan 7 stock) := by
  intro j hj
  interval_cases j
  · exact old0
  · exact old1
  · exact old2
  · exact old3
  · exact old4
  · exact old5
  intro n z
  rw [← (eqRows_iff _ _).mp trace6, value_tidy]

end Bilayer.Triplet.Cluster.Diagram.Slices.Wide7
