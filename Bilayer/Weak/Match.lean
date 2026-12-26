module

public import Bilayer.Weak.Near

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated Bilayer.Resolution


variable {n : ℕ} {g r : ℝ} {P : Period} {v : Wave (plane n)} {u : Wave (box n g)}
  {F : Finset Cell} {a m : ℝ} {ω : State}
attribute [-instance] XY.configFintype

/-! # All single-layer density minimizers have the same total spin intensity -/

theorem actual {η : XY.State} (hw : Bulk 0 ω)
    (hm : XY.Square.Minimizes (1/2) 1 2 η) :
    XY.condensate η + XY.Square.bz η = 6 * bragg ω := by
  obtain ⟨ξ,hξ,hh,hz⟩ := reduce_zero hw
  have he := XY.Square.EasyAxis.unique (t:=1/2) (K:=1) (ω:=η) (η:=ξ)
    (by norm_num) (by norm_num) (by norm_num; exact hm) (by norm_num; exact hξ)
  unfold XY.Square.EasyAxis.intensity at he
  linarith

theorem same_zero {ξ : State} (hw : Bulk 0 ω) (hx : Bulk 0 ξ) : bragg ω = bragg ξ := by
  obtain ⟨η,hm,_⟩ := reduce_zero hw
  linarith [actual hw hm,actual hx hm]

theorem actual_floor {η : XY.State} (hw : Bulk 0 ω)
    (hm : XY.Square.Minimizes (1/2) 1 2 η) (hF : F.Nonempty) :
    6 * bragg ω ≤ score F η := by
  rw [score_minimizer hm,← actual hw hm]
  exact add_le_add (XY.condensate_le hm.1 hF) (XY.Square.bz_window hm.1 F hF)

theorem actual_ceiling {η : XY.State} (hw : Bulk 0 ω)
    (hm : XY.Square.Minimizes (1/2) 1 2 η) (L : ℕ) :
    score (XY.Square.square L) η ≤ 6 * bragg ω + 6/((L:ℝ)+3) := by
  have hp := XY.Square.Instrument.pair_error (t:=1/2) (K:=1) (ω:=η)
    (by norm_num) (by norm_num) (by norm_num; exact hm) L
  have hc := XY.Square.Instrument.checker_error (t:=1/2) (K:=1) (ω:=η)
    (by norm_num) (by norm_num) (by norm_num; exact hm) L
  rw [score_minimizer hm,← actual hw hm]
  have bound (x : ℝ) (h : x ≤ 4) :
      3 * Real.sqrt x / (2*((L:ℝ)+3)) ≤ 3 / ((L:ℝ)+3) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hs : Real.sqrt x ≤ 2 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
    nlinarith [mul_le_mul_of_nonneg_right hs (show 0 ≤ (L:ℝ) + 3 by positivity)]
  have ht : 6 / ((L:ℝ)+3) = 3 / ((L:ℝ)+3) + 3 / ((L:ℝ)+3) := by ring
  linarith only [hp.trans (bound _ (by norm_num)),hc.trans (bound _ (by norm_num)),ht]

end Bilayer.Weak
