module

public import Bilayer.Iris.Control
public import Bilayer.Iris.Trace.Identified
public import Bilayer.Iris.Start.Final
public import Bilayer.Iris.End.Final

/-! Join the certified endpoint sums for every state, and only then apply the bulk limit. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


open Sheet.Trace

theorem guaranteed : Guarantee :=
  certify identified bounded2 bounded3 bounded4 bounded5
    (Atlas.plane_profits Layers.Atlas.Iris.Left.earns)
    (Atlas.plane_profits Layers.Atlas.Iris.Right.earns)
    Atlas.Mix.earns Atlas.Station.compensation
    Atlas.Start.all_fees Atlas.Start.sum_fees Atlas.Start.all_zero
    Atlas.End.all_fees Atlas.End.sum_fees Atlas.End.all_zero

/-- No passage to a limit in the coupling is required. -/
theorem interval {g : ℝ} (hg : 0 ≤ g) (ht : g ≤ 0.022)
    {ω : Bilayer.State} (hω : Bilayer.Bulk g ω) : 1/20000 ≤ Bilayer.bragg ω :=
  guaranteed.order hg ht hω

end XY.Square.Layers.Both
