module

public import Bilayer.Tight.Free

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {x y : Poly R} {M : Finset R} {z u a b B H : ℝ}

/-! # Two occupied endpoints -/

theorem reduced_internal (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (h : i ≠ j)
    (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) (hB : total (balance z u i j x) ≤ H)
    (hyi : Filled i y) (hyj : Filled j y) :
    total (bill z u i j x y) ≤
      (1-portion u)/2 * total (scatt i j y) +
      loadPair a b B * (1/(2*z^2) * total (tracePair i j y)) +
      (H+credit u+portion u/2) * total y := by
  have hc : 0 ≤ credit u := by unfold credit; positivity
  have ht := (total_mul _ y).trans (mul_le_mul_of_nonneg_right hB (total_nonneg _))
  have hL := (total_mul _ (away i (pairOp z i j y))).trans
    (mul_le_mul_of_nonneg_right (reduced_inverse hi hj hp) (total_nonneg _))
  rw [total_return hz h hyi hyj] at hL
  have hr := recoil_le hz hu hu' h hyi hyj
  rw [total_scatter hz h hyi hyj] at hr
  have eq : hit i (pairOp z i j y) + localInverse i j x * away i (pairOp z i j y) =
      recoil z u i j y +
        (localInverse i j x - deposit z u i j) * away i (pairOp z i j y) := by
    rw [recoil,sub_mul]
    abel
  rw [internal_formula hz h hx u hyi hyj,eq]
  refine (total_sub _ _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact (add_le_add ((total_sub _ _).trans (add_le_add ((total_add _ _).trans
    (add_le_add hr hL)) ht)) le_rfl).trans_eq (by ring)

theorem drop_share (z a b B : ℝ) :
    dropPair z a b B ≤ dropPair z a a B / 2 + dropPair z b b B / 2 := by
  have h : a*b ≤ (a*a+b*b)/2 := by nlinarith [sq_nonneg (a-b)]
  have hq : 0 ≤ q z := by unfold q; positivity
  unfold dropPair
  refine le_trans (div_le_div_of_nonneg_right (add_le_add le_rfl
    (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 3))) (by positivity)) (le_of_eq ?_)
  ring

end Bilayer.Triplet.Cluster
