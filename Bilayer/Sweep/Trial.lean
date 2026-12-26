module

public import Bilayer.Sweep.Atlas
public import Bilayer.Cert.Line

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # Certified rational affine lower bounds on the binding energy -/

variable {z : ℕ → ℕ} {m j e t : ℕ}

theorem on_link (z : ℕ → ℕ) (hl : Large P 6) (hd : step P = Pauli.Patch.disp)
    (r : Cells P) (d : Fin 5) :
    (den (weights z) (plan (isRung d)) : ℝ) *
        (1 - 2 * swapCost (two (knobs z) P) (src (r,d)) (dst (r,d))) =
      (value (weights z) (plan (isRung d)) : ℝ) := by
  have h := atlas_layout d
  have h₁ := chart_left h hl r
  have h₂ := chart_right h hl r hd
  have h₃ := energy_of_steps (weights_valid z) (plan_ready (isRung d))
    (c:=h.chart hl r) (by rw [h₁]; rfl) (by rw [h₂]; rfl)
  rw [h₁,h₂] at h₃
  have hv := swap_avg (two (knobs z) P) (across (r,d) (r,d))
  rw [two_mass,avg_of_layout h hl hd r _ (local_X _),
    avg_of_layout h hl hd r _ (local_T _),avg_of_layout h hl hd r _ (local_R _)] at hv
  rw [hv,← h₃,plan]
  ring

theorem link_bound (hl : Large P 6) (hd : step P = Pauli.Patch.disp)
    (r : Cells P) (d : Fin 5) (hc : Charge z j m (isRung d)) :
    swapCost (two (knobs z) P) (src (r,d)) (dst (r,d)) ≤ 1/2 - j * (m:ℝ) / 100000000 := by
  apply le_of_mul_le_mul_left _ (show 0 < (den (weights z) (plan (isRung d)) : ℝ) by
    exact_mod_cast den_pos (weights_valid z) _)
  have h : (2 : ℝ) * j * m * (den (weights z) (plan (isRung d)) : ℝ)
      ≤ 100000000 * (value (weights z) (plan (isRung d)) : ℝ) := by
    unfold Charge at hc
    exact_mod_cast hc
  rw [← on_link z hl hd r d] at h
  linarith


theorem two_trial (hz : Verified z e t) (hn : 2 < n) (hg : 0 ≤ g)
    {u : Wave (box n g)} (hu : Ground (box n g) u) :
    (e : ℝ)/100000000 + (t : ℝ)/100000000 * g ≤ binding u := by
  let P := box n g
  let v := two (knobs z) P
  have hl : Large P 6 := box_large g (by unfold side; omega)
  have hd : step P = Pauli.Patch.disp := rfl
  have hv : energy P v ≤ ∑ _ : Cells P, ∑ d : Fin 5,
      P.w d * (1/2 - (if d = 0 then 4*(t:ℝ) else e) / 100000000) := by
    refine sum_le_sum fun r _ => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (P.nn d)
    change swapCost v (src (r,d)) (dst (r,d)) ≤ _
    by_cases hd' : d = 0
    · subst d; simpa using link_bound hl hd r 0 hz.2
    have hm : Charge z 1 e (isRung d) := by rw [isRung,decide_eq_false hd']; exact hz.1
    simpa [hd'] using link_bound hl hd r d hm
  apply le_of_mul_le_mul_left _ (vol_pos P)
  rw [binding_eq hu.1]
  have hh : energy P u ≤ ∑ _ : Cells P, ∑ d : Fin 5,
      P.w d * (1/2 - (if d = 0 then 4*(t:ℝ) else e) / 100000000) :=
    (hu.2 v (two_mass _ _)).trans hv
  unfold P at *
  rw [vol_cells,weight]
  simp only [sum_const,card_univ,nsmul_eq_mul,Fin.sum_univ_five,
    show (box n g).w 0 = g from max_eq_left hg,
    show (box n g).w 1 = 1 from ite_eq_right (by omega),
    show (box n g).w 2 = 1 from ite_eq_right (by omega),
    show (box n g).w 3 = 1 from ite_eq_right (by omega),
    show (box n g).w 4 = 1 from ite_eq_right (by omega)] at hh ⊢
  norm_num at hh
  linarith only [hh]

open Cert

theorem interval {A B : Line} {l r ρ : ℝ} (ha : A.Holds) (hb : B.Holds)
    (hz : Verified z e t)
    (h : Line.Covers A B l r ρ ((e:ℝ)/100000000) ((t:ℝ)/100000000))
    (hl : l ≤ g) (hr : g ≤ r) {ω : State} (hω : Bulk g ω) : ρ ≤ bragg ω := by
  have ha' := h.2.1.trans hl
  have hb' := h.2.2.1.trans hl
  have hg := ha.1.le.trans ha'
  apply bragg_of_peak hω
  filter_upwards [ha.2 _ ha',hb.2 _ hb',eventually_gt_atTop 2] with n h₁ h₂ hn
  intro u hu
  exact Line.solve h hl hr (rungC_nn hg hu) (two_trial hz hn hg hu) (h₁ u hu) (h₂ u hu)

end Bilayer.Sweep
