module

public import Bilayer.Resolution.Pole

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # Splitting the low-momentum disk from the rest -/

variable {M : ℕ}

theorem pole_far (hM : 0 < M) (k : Rung n) (h : side n / M < radius k) :
    pole (gamma k) ≤ (M:ℝ) / 2 := by
  have hr : 0 < (radius k:ℝ) := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) h
  have hl : (side n:ℝ) ≤ radius k * (M:ℝ) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mp h |>.le
  apply (pole_bound k).trans
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem mask_nonneg (n : ℕ) (F : Finset Cell) (k : Rung n) : 0 ≤ mask n F k :=
  sq_nonneg _

theorem mask_pole (hM : 0 < M) (F : Finset Cell) (k : Rung n) :
    mask n F k * pole (gamma k) ≤
    (F.card:ℝ)^2 * (if radius k ≤ side n / M then pole (gamma k) else 0) +
      (M:ℝ)/2 * mask n F k := by
  have hm := mask_nonneg n F k
  split
  · exact (mul_le_mul_of_nonneg_right (mask_le n F k) (pole_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [mul_zero,zero_add,mul_comm]
    exact mul_le_mul_of_nonneg_right (pole_far hM k (lt_of_not_ge h)) hm

theorem mask_pole_sum (hM : 0 < M) (h : Set.InjOn (wrap n) F) :
    (∑ k : Rung n, mask n F k * pole (gamma k)) ≤
      (F.card:ℝ)^2 * ((side n:ℝ) / M * (8 * side n)) +
        (M:ℝ)/2 * ((side n:ℝ)^2 * F.card) := by
  have hs := sum_le_sum (s:=univ) fun (k : Rung n) _ => mask_pole hM F k
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,mask_sum h,card_rungs,Nat.cast_pow] at hs
  have hdiv : ((side n / M : ℕ) : ℝ) ≤ (side n : ℝ) / M := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (side n) M
  exact hs.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((disk_bound n (side n / M)).trans (mul_le_mul_of_nonneg_right hdiv (by positivity)))
      (sq_nonneg _)) le_rfl)

theorem vol_rungs (n : ℕ) (g : ℝ) : vol (box n g) = (side n:ℝ)^2 * 2 := by
  rw [vol_cells]
  change (Fintype.card (Rung n) : ℝ) * 2 = _
  rw [card_rungs,Nat.cast_pow]

theorem mask_error (hM : 0 < M) (h : Set.InjOn (wrap n) F) (hA : M^2 ≤ F.card) (g : ℝ) :
    (∑ k : Rung n, mask n F k * pole (gamma k)) ≤
      5 / M * vol (box n g) * (F.card:ℝ)^2 := by
  apply (mask_pole_sum hM h).trans
  have he : (M:ℝ)^2 ≤ (F.card:ℝ) := by exact_mod_cast hA
  rw [vol_rungs]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right he
    (show 0 ≤ (F.card:ℝ) * (side n:ℝ)^2 by positivity),
    show 0 ≤ (F.card:ℝ)^2 * (side n:ℝ)^2 by positivity]


end Bilayer.Resolution
