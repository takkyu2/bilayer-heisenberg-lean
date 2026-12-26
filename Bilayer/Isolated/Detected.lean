module

public import Bilayer.Isolated.Averages
public import XXZ.BandsTransfer

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order


/-! # What the single-layer detection estimate implies for a bilayer -/

abbrev Detection := XY.Square.Bands.Detected (1/2) 1 (1/3) (27/10000)

theorem detected_minimizer (h : Detection) {η : XY.State}
    (he : XY.Square.Minimizes (1/2) 1 2 η) :
    81/10000 ≤ XY.condensate η + XY.Square.bz η := by
  have H := h.bulk (ω:=η) (by norm_num) (by norm_num) (by constructor <;> norm_num)
    (by norm_num; exact he)
  norm_num [XY.Square.EasyAxis.intensity] at H
  linarith

theorem order_of_detection (h : Detection) {ω : State} (hw : Bulk 0 ω) :
    27/20000 ≤ bragg ω := by
  obtain ⟨η,he,hx,hz⟩ := reduce_zero hw
  linarith [detected_minimizer h he]

end Bilayer.Isolated
