module

public import Bilayer.Tight.Inverse

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {x y : Poly R} {M : Finset R} {z u a b B H : ℝ}

/-! # One occupied endpoint -/

def reducedFree (z u a b B H : ℝ) :=
  1/2 + (817/1000)*a + reducedMix z u b a B * b + H + b*(H+credit u)

theorem reduced_single (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) (hB : total (balance z u i j x) ≤ H)
    (hfi : Isotropic (single i j x)) (hfj : Isotropic (single j i x))
    (hyi : Filled i y) (hyj : Clear j y) :
    total (bill z u i j x y) ≤ reducedFree z u a b B H * total y := by
  have hq := q_pos hz
  have ha := (total_nonneg _).trans hi
  have hb := (total_nonneg _).trans hj
  have hp' := (total_nonneg _).trans hp
  have hn : 0 ≤ reducedMix z u b a B := by
    have := portion_le hu'
    have := portion_nonneg hu
    unfold reducedMix loadPair
    positivity
  have hL := (joint_hop hz h (single_filled i j x) (single_clear i j x) hyi hyj hfi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (total_nonneg _))
  have hd := reduced_match (B:=B) hz hu hu' h.symm hj hi
    (by rw [joint_symm hx,deposit_swap h.symm]; exact hp)
    _ _ (single_filled j i x) (single_clear j i x) hfj hyj hyi
  have hD := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hn) (total_nonneg _))
  have he : localInverse j i x = localInverse i j x := by
    rw [inverse_pair j i x,inverse_pair i j x,reverseDouble,reverseDouble,
      joint_symm hx j i,mul_comm (single j i x)]
    abel
  rw [he,pair_swap h.symm] at hD
  have ht := (total_mul _ y).trans (mul_le_mul_of_nonneg_right hB (total_nonneg _))
  have hR := (total_mul _ _).trans
    (mul_le_mul hj ((total_mul _ y).trans
      (mul_le_mul_of_nonneg_right (return_le hu hB) (total_nonneg _))) (total_nonneg _) hb)
  rw [free_formula hz h hx u hyi hyj]
  exact (total_sub _ _).trans ((add_le_add ((total_add _ _).trans (add_le_add
    ((total_sub _ _).trans (add_le_add (pair_singleL hz h hyi hyj).2.2 hL)) hD))
    ((total_sub _ _).trans (add_le_add ht hR))).trans_eq (by unfold reducedFree; ring))

end Bilayer.Triplet.Cluster
