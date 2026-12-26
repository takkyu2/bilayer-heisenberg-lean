module

public import Bilayer.Weak.Scale

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n : ℕ} {g : ℝ} {P : Period} {v : Wave (plane n)} {u : Wave (box n g)}
  {F : Finset Cell} {a m : ℝ}

attribute [-instance] XY.configFintype

/-! # How much planar energy can be lost through adding the rungs? -/

theorem swap_bound (w : Wave P) (i j : Site P) : |swapCost w i j| ≤ mass w := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s:=univ) fun σ _ => dot_abs (w σ) (w (pre (Equiv.swap i j) σ))
  rw [← sum_div,sum_add_distrib,Equiv.sum_comp (pre (Equiv.swap i j))
    (fun σ => ‖w σ‖^2),add_self_div_two] at h
  exact h

def rungSum (u : Wave (box n g)) := ∑ r : Rung n, swapCost u (r,false) (r,true)

theorem rung_bound {w : Wave (box n g)} (h : mass w = 1) :
    |rungSum w| ≤ (Fintype.card (Rung n):ℝ) := by
  have he := sum_le_sum (s:=univ) fun (r : Rung n) _ => swap_bound w (r,false) (r,true)
  rw [h,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  exact (abs_sum_le_sum_abs _ _).trans he

theorem variational (hg : 0 ≤ g) (w : Wave (box n g)) :
    energy (box n g) w = g * rungSum w + energy (box n 0) w := by
  erw [energy_eq_bonds,energy_eq_bonds (P:=box n 0),box_bonds hg (swapCost_symm _),
    box_bonds (g:=0) le_rfl (swapCost_symm _),zero_mul,zero_add]
  rfl

theorem loss_le (hg : 0 ≤ g) (hu : Ground (box n g) u) (hv : Ground (plane n) v) :
    splitLoss v u ≤ 2 * g * (Fintype.card (Rung n):ℝ) := by
  let w : Wave (box n g) := tensor v v
  have hw : mass w = 1 := (tensor_ground hv).1
  have ht : splitLoss v w = 0 := tensor_loss hv
  have he := hu.2 w hw
  have hr := mul_le_mul_of_nonneg_left (abs_le.mp (rung_bound hw)).2 hg
  have hs := mul_le_mul_of_nonneg_left (abs_le.mp (rung_bound hu.1)).1 hg
  rw [variational hg,variational hg] at he
  erw [splitLoss_eq]
  erw [splitLoss_eq] at ht
  erw [hu.1]
  erw [hw] at ht
  linarith

def layered (F : Finset Cell) (w : Wave (box n 0)) :=
  (∑ y, planar F (sliceL w y)) + ∑ x, planar F (sliceR w x)

theorem signed_sliced {r : ℝ} (he : ∀ w, signedEstimate r F a m v w) (w : Wave (box n 0)) :
    (Fintype.card (Rung n):ℝ) * a * (2 * mass w) ≤
      r * layered F w + m/2 * splitLoss v w := by
  have h := add_le_add (sum_le_sum (s:=univ) fun y _ => he (sliceL w y))
    (sum_le_sum (s:=univ) fun x _ => he (sliceR w x))
  simp only [sum_add_distrib,← mul_sum,← (split_mass w).1,
    ← (split_mass w).2,← residue_self] at h
  rw [layered,splitLoss]
  linarith

theorem signed_layered {r : ℝ} (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hm : 0 ≤ m) (hv : Ground (plane n) v) (he : ∀ w, signedEstimate r F a m v w) :
    (Fintype.card (Rung n):ℝ) * (2*a - m*g) ≤ r * layered F u := by
  have h := signed_sliced he u
  erw [hu.1] at h
  linarith [mul_le_mul_of_nonneg_left (loss_le hg hu hv) hm]

theorem sliced (he : ∀ w, estimate F a m v w) (w : Wave (box n 0)) :
    (Fintype.card (Rung n):ℝ) * a * (2 * mass w) ≤
      layered F w + m/2 * splitLoss v w := by
  simpa only [one_mul] using signed_sliced (r:=1) he w

theorem layered_lower (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hm : 0 ≤ m) (hv : Ground (plane n) v) (he : ∀ w, estimate F a m v w) :
    (Fintype.card (Rung n):ℝ) * (2*a - m*g) ≤ layered F u := by
  simpa only [one_mul] using signed_layered (r:=1) hg hu hm hv he

end Bilayer.Weak
