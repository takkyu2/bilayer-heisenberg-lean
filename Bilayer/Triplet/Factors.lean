module

public import Bilayer.Triplet.Columns

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Local factors resolved by both endpoint occupations -/

variable {i j : R} {x y : Poly R} {z r s p : ℝ}

def single (i j : R) (x : Poly R) := away j (activity i x)
def joint (i j : R) (x : Poly R) := hit j (activity i x)
def double (i j : R) (x : Poly R) := joint i j x + single i j x * single j i x
def reverseDouble (i j : R) (x : Poly R) :=
  single i j x * single j i x - joint i j x

theorem single_filled (i j : R) (x : Poly R) : Filled i (single i j x) :=
  (filled_activity _ _).away' _

theorem single_clear (i j : R) (x : Poly R) : Clear j (single i j x) :=
  clear_away _ _

theorem joint_filled (i j : R) (x : Poly R) :
    Filled i (joint i j x) ∧ Filled j (joint i j x) :=
  ⟨(filled_activity _ _).hit' _,filled_hit _ _⟩

theorem joint_symm (hx : x 0 = 1) (i j : R) : joint i j x = joint j i x := hit_cross j i hx

theorem double_filled (i j : R) (x : Poly R) :
    Filled i (double i j x) ∧ Filled j (double i j x) :=
  ⟨(joint_filled i j x).1.add ((single_filled _ _ _).mul _),
    (joint_filled i j x).2.add ((single_filled _ _ _).mul_right _)⟩

theorem reverse_filled (i j : R) (x : Poly R) :
    Filled i (reverseDouble i j x) ∧ Filled j (reverseDouble i j x) :=
  ⟨((single_filled _ _ _).mul _).sub (joint_filled i j x).1,
    ((single_filled _ _ _).mul_right _).sub (joint_filled i j x).2⟩

theorem split_activity (i j : R) (x : Poly R) : single i j x + joint i j x = activity i x :=
  split_hit _ _

theorem split_total (i j : R) (x : Poly R) :
    total (single i j x) + total (joint i j x) = total (activity i x) :=
  (total_split _ _).symm

theorem active_pair (i j : R) (x : Poly R) :
    localFactor i j x = 1 + single i j x + single j i x + double i j x := by
  have h₀ := (joint_filled i j x).2.mul_zero (single_filled j i x)
  change (1 + activity i x) * (1 + single j i x) = _
  rw [← split_activity i j, double]
  linear_combination h₀

theorem inverse_pair (i j : R) (x : Poly R) :
    localInverse i j x = 1 - single i j x - single j i x + reverseDouble i j x := by
  have h₀ := (joint_filled i j x).2.mul_zero (single_filled j i x)
  change (1 - activity i x) * (1 - single j i x) = _
  rw [← split_activity i j, reverseDouble]
  linear_combination h₀

theorem double_bound (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) :
    total (double i j x) ≤ p+s^2 ∧ total (reverseDouble i j x) ≤ p+s^2 := by
  have hM := (total_mul _ _).trans (mul_le_mul hi hj (total_nonneg _) ((total_nonneg _).trans hi))
  rw [sq]
  exact ⟨(total_add _ _).trans (add_le_add hp hM),
    (total_sub _ _).trans ((add_le_add hM hp).trans_eq (add_comm _ _))⟩

theorem inverse_bound (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) :
    total (localInverse i j x) ≤ 1+2*s+(p+s^2) := by
  rw [inverse_pair]
  refine (total_add _ _).trans (add_le_add ((total_sub _ _).trans ?_) (double_bound hi hj hp).2)
  exact (add_le_add ((total_sub _ _).trans (add_le_add total_one.le hi)) hj).trans_eq (by ring)

theorem localFactor_left (hy : Filled i y) (j : R) (x : Poly R) :
    localFactor i j x * y = y + single j i x * y := by
  rw [active_pair, add_mul, add_mul, add_mul, one_mul, (single_filled i j x).mul_zero hy,
    (double_filled i j x).1.mul_zero hy, add_zero, add_zero]

theorem inverse_left (hy : Filled i y) (j : R) (x : Poly R) :
    localInverse i j x * y = y - single j i x * y := by
  rw [inverse_pair, add_mul, sub_mul, sub_mul, one_mul, (single_filled i j x).mul_zero hy,
    (reverse_filled i j x).1.mul_zero hy, sub_zero, add_zero]

theorem inverse_right (hy : Filled j y) (i : R) (x : Poly R) :
    localInverse i j x * y = y - single i j x * y := by
  rw [inverse_pair, add_mul, sub_mul, sub_mul, one_mul, (single_filled j i x).mul_zero hy,
    (reverse_filled i j x).2.mul_zero hy, sub_zero, add_zero]

theorem inverse_both (hi : Filled i y) (hj : Filled j y) (x : Poly R) :
    localInverse i j x * y = y := by
  rw [inverse_left hi,(single_filled j i x).mul_zero hj,sub_zero]

theorem inverse_left_bound (hy : Filled i y) (hj : total (single j i x) ≤ s) :
    total (localInverse i j x * y) ≤ (1+s) * total y := by
  rw [inverse_left hy,add_mul,one_mul]
  exact (total_sub _ _).trans (add_le_add le_rfl
    ((total_mul _ _).trans (mul_le_mul_of_nonneg_right hj (total_nonneg _))))

theorem inverse_right_bound (hy : Filled j y) (hi : total (single i j x) ≤ s) :
    total (localInverse i j x * y) ≤ (1+s) * total y := by
  rw [inverse_right hy,add_mul,one_mul]
  exact (total_sub _ _).trans (add_le_add le_rfl
    ((total_mul _ _).trans (mul_le_mul_of_nonneg_right hi (total_nonneg _))))

theorem pair_swap (h : i ≠ j) (z : ℝ) : pairOp z i j = pairOp z j i := by
  have he (k : Key R) : edgeCol i j k = edgeCol j i k := by
    rw [edgeCol,edgeCol]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    have ht (x y u v : Color) : coupling x y u v = coupling y x v u := by
      revert x y u v
      decide +kernel
    have hw : writePair k i j b a = writePair k j i a b := by
      funext r
      by_cases hi : r = i
      · simp [hi,writePair,h]
      · simp [hi,writePair]
    rw [ht,hw]
  rw [pairOp,pairOp,edge,edge,funext he]

end Bilayer.Triplet
