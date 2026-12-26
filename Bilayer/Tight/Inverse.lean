module

public import Bilayer.Tight.Return

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {x y : Poly R} {M : Finset R} {z u a b B H : ℝ}

/-! # Removing the nearest pair from the triangle inequality -/

def reducedMix (z u a b B : ℝ) :=
  (1-portion u)*(289/500)+portion u/2 + loadPair a b B * (1/(6*q z))

theorem portion_nonneg (hu : 0 ≤ u) : 0 ≤ portion u := by unfold portion; positivity
theorem portion_le (hu' : u ≤ 1) : 0 ≤ 1-portion u := by unfold portion; linarith

theorem reduced_inverse (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) :
    total (localInverse i j x - deposit z u i j) ≤ loadPair a b B := by
  have hM := (total_mul _ _).trans (mul_le_mul hi hj (total_nonneg _) ((total_nonneg _).trans hi))
  rw [inverse_pair,reverseDouble,add_sub_assoc,sub_sub _ (joint i j x)]
  refine (total_add _ _).trans (add_le_add ((total_sub _ _).trans ?_)
    ((total_sub _ _).trans ((add_le_add hM hp).trans_eq (add_comm _ _))))
  exact add_le_add ((total_sub _ _).trans (add_le_add total_one.le hi)) hj

theorem reduced_match (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (h : i ≠ j)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B)
    (v w : Poly R) (vi : Filled i v) (vj : Clear j v) (hv : Isotropic v)
    (wi : Clear i w) (wj : Filled j w) :
    total (localInverse i j x * pairOp z i j (v*w)) ≤
      reducedMix z u a b B * total v * total w := by
  obtain ⟨hb,_,_,_⟩ := pair_double hz h (vi.mul w) (wj.mul_right v)
  obtain ⟨ha,hc⟩ := match_prod hz h vi vj hv wi wj
  have hs := (total_nonneg _).trans hi
  have hb' := (total_nonneg _).trans hj
  have hp' := (total_nonneg _).trans hp
  have he : 0 ≤ loadPair a b B := by unfold loadPair; positivity
  let t := pairOp z i j (v*w)
  have eq : localInverse i j x * t =
      (localInverse i j x - deposit z u i j) * away i t + recoil z u i j (v*w) := by
    conv_lhs => rw [← split_hit i t,mul_add,inverse_both (filled_hit _ _) hb]
    rw [sub_mul,recoil]
    unfold t
    abel
  have hr := (recoil_le hz hu hu' h (vi.mul w) (wj.mul_right v)).trans (add_le_add
    (mul_le_mul_of_nonneg_left hc (portion_le hu'))
    (mul_le_mul_of_nonneg_left (total_mul v w) (div_nonneg (portion_nonneg hu) (by norm_num))))
  rw [eq]
  exact (total_add _ _).trans ((add_le_add ((total_mul _ _).trans
    (mul_le_mul (reduced_inverse hi hj hp) ha (total_nonneg _) he)) hr).trans_eq
      (by unfold reducedMix; ring))

end Bilayer.Triplet.Cluster
