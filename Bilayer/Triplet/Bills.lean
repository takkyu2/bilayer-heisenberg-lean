module

public import Bilayer.Triplet.Credit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Removing the positive diagonal part in the excitation estimate -/

def bill (z u : ℝ) (i j : R) (x : Poly R) : Op R :=
  fluct (pairOp z i j) x - (credit u : ℂ) • (hit i + hit j)

def vacantBill (z s p b : ℝ) :=
  1/2 + s + sharedCost z s p*s + fall z s b + s*fall z s p

theorem bill_eq (z u : ℝ) (i j : R) (x y : Poly R) :
    bill z u i j x y = fluct (pairOp z i j) x y -
      (credit u:ℂ) • (hit i y + hit j y) := rfl

variable {z u s p b : ℝ} {i j : R} {x y : Poly R}

theorem bill_swap (h : i ≠ j) (z u : ℝ) (x : Poly R) : bill z u i j x = bill z u j i x := by
  rw [bill,bill,pair_swap h,add_comm (hit i)]

theorem bill_single (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hb : total (joint i j x + deposit z u i j) ≤ b)
    (hfi : paint (single i j x) = single i j x)
    (hfj : paint (single j i x) = single j i x)
    (hyi : Filled i y) (hyj : Clear j y) :
    total (bill z u i j x y) ≤ vacantBill z s p b * total y := by
  have hs := (total_nonneg _).trans hi
  obtain ⟨_,_,hl⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  have hL := (total_mul _ y).trans (mul_le_mul_of_nonneg_right
    (hl.trans (mul_le_mul_of_nonneg_left hi (by norm_num))) (total_nonneg _))
  have hB := (total_mul _ y).trans
    (mul_le_mul_of_nonneg_right (balance_le hz h hi hj hb hfi) (total_nonneg _))
  have hR := (total_mul _ _).trans (mul_le_mul hj ((total_mul _ y).trans
    (mul_le_mul_of_nonneg_right (fall_le hz h hi hj hp hfi) (total_nonneg _))) (total_nonneg _) hs)
  have he : bill z u i j x y =
      dressed (pairOp z i j) x y - (pairOp z i j (single i j x) * y +
      (balance z u i j x * y - single j i x * (returnPart z i j x * y))) := by
    rw [bill_eq,fluct_eq,hyi,hyj,add_zero,hat_left hz h hx hyi,inverse_left (hyi.mul_right _),
      balance,add_mul,smul_mul_assoc,one_mul]
    abel
  rw [he]
  exact (total_sub _ _).trans ((add_le_add (dressed_one_bound hz h hx hi hj hp hfj hyi hyj)
    ((total_add _ _).trans (add_le_add hL ((total_sub _ _).trans (add_le_add hB hR))))).trans_eq
    (by unfold vacantBill; ring))

theorem bill_double (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hb : total (joint i j x + deposit z u i j) ≤ b)
    (hfi : paint (single i j x) = single i j x)
    (hyi : Filled i y) (hyj : Filled j y) :
    total (bill z u i j x y) ≤ (doubleCost z s p + fall z s b + credit u) * total y := by
  obtain ⟨_,hl,_⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  have hB := (total_mul _ y).trans
    (mul_le_mul_of_nonneg_right (balance_le hz h hi hj hb hfi) (total_nonneg _))
  have he : bill z u i j x y =
      dressed (pairOp z i j) x y - balance z u i j x * y - (credit u:ℂ) • y := by
    rw [bill_eq,fluct_eq,hat_left hz h hx hyi,hl.mul_zero hyj,zero_add,
      inverse_both (hyi.mul_right _) (hyj.mul_right _),hyi,hyj,smul_add,
      balance,add_mul,smul_mul_assoc,one_mul]
    abel
  have hc : 0 ≤ credit u := by unfold credit; positivity
  rw [he,add_mul,add_mul]
  refine (total_sub _ _).trans (add_le_add ((total_sub _ _).trans
    (add_le_add (dressed_double hz h hx hi hj hp hyi hyj) hB)) ?_)
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]

theorem bill_le (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hb : total (joint i j x + deposit z u i j) ≤ b)
    (hfi : paint (single i j x) = single i j x)
    (hfj : paint (single j i x) = single j i x) {K : ℝ}
    (h₁ : vacantBill z s p b ≤ K) (h₂ : doubleCost z s p + fall z s b + credit u ≤ 2*K)
    (y : Poly R) :
    total (bill z u i j x y) ≤ K * (total (hit i y) + total (hit j y)) := by
  refine double_hit_bound ?_ ?_ ?_ ?_ y
  · intro w wi wj
    rw [bill_eq,wi,wj,add_zero,smul_zero,sub_zero]
    exact (pair_local hz i j).fluct_vanish wi wj x
  · exact fun w wi wj => (bill_single hz h hx hi hj hp hb hfi hfj wi wj).trans
      (mul_le_mul_of_nonneg_right h₁ (total_nonneg _))
  · intro w wj wi
    rw [bill_swap h]
    rw [joint_symm hx] at hp hb
    rw [deposit_swap h] at hb
    exact (bill_single hz h.symm hx hj hi hp hb hfj hfi wj wi).trans
      (mul_le_mul_of_nonneg_right h₁ (total_nonneg _))
  · exact fun w wi wj => (bill_double hz hu h hx hi hj hp hb hfi wi wj).trans
      (mul_le_mul_of_nonneg_right h₂ (total_nonneg _))

end Bilayer.Triplet
