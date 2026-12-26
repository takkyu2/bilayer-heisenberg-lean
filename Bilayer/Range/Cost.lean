module

public import Bilayer.Range.Use

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

variable {a : Atlas} {z : ℕ → ℕ} {H : Plate} {o : Cells P} {l : List Step}

variable {e t m j : ℕ}

theorem link_bound (hw : Large P 16) (hz : z 8 = 0) (hl : Large P 6) (hd : step P = Pauli.Patch.disp)
    (r : Cells P) (d : Fin 5) (hc : Beats z j m (isRung d)) :
    swapCost (full z P) (src (r,d)) (dst (r,d)) ≤ 1/2 - j * (m:ℝ) / 100000000 := by
  apply le_of_mul_le_mul_left _ (show 0 < (priceInt z (isRung d) : ℝ) by
    exact_mod_cast priceInt_pos z _)
  have h : (2 : ℝ) * j * m * (priceInt z (isRung d) : ℝ)
      ≤ 100000000 * (valueInt z (isRung d) : ℝ) := by
    unfold Beats at hc
    exact_mod_cast hc
  rw [← on_link hw hz hl hd r d] at h
  linarith


theorem long_trial (hz : Proven z e t) (hn : 7 < n) (hg : 0 ≤ g)
    {u : Wave (box n g)} (hu : Ground (box n g) u) :
    (e : ℝ)/100000000 + (t : ℝ)/100000000 * g ≤ binding u := by
  let P := box n g
  let v := full z P
  have hl : Large P 6 := box_large g (by unfold side; omega)
  have hw : Large P 16 := box_large g (by unfold side; omega)
  have hd : step P = Pauli.Patch.disp := rfl
  have hv : energy P v ≤ ∑ _ : Cells P, ∑ d : Fin 5,
      P.w d * (1/2 - (if d = 0 then 4*(t:ℝ) else e) / 100000000) := by
    refine sum_le_sum fun r _ => sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (P.nn d)
    change swapCost v (src (r,d)) (dst (r,d)) ≤ _
    by_cases hd' : d = 0
    · subst d; simpa using link_bound hw hz.1 hl hd r 0 hz.2.2
    have hm : Beats z 1 e (isRung d) := by rw [isRung,decide_eq_false hd']; exact hz.2.1
    simpa [hd'] using link_bound hw hz.1 hl hd r d hm
  apply le_of_mul_le_mul_left _ (vol_pos P)
  rw [binding_eq hu.1]
  have hh : energy P u ≤ ∑ _ : Cells P, ∑ d : Fin 5,
      P.w d * (1/2 - (if d = 0 then 4*(t:ℝ) else e) / 100000000) :=
    (hu.2 v (full_mass _ _)).trans hv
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
    (hz : Proven z e t)
    (h : Line.Covers A B l r ρ ((e:ℝ)/100000000) ((t:ℝ)/100000000))
    (hl : l ≤ g) (hr : g ≤ r) {ω : State} (hω : Bulk g ω) : ρ ≤ bragg ω := by
  have ha' := h.2.1.trans hl
  have hb' := h.2.2.1.trans hl
  have hg := ha.1.le.trans ha'
  apply bragg_of_peak hω
  filter_upwards [ha.2 _ ha',hb.2 _ hb',eventually_gt_atTop 7] with n h₁ h₂ hn
  intro u hu
  exact Line.solve h hl hr (rungC_nn hg hu) (long_trial hz hn hg hu) (h₁ u hu) (h₂ u hu)

end Bilayer.Range
