module

public import Bilayer.Spin.Factor

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # A one-ended edge, including the scalar part of the return -/

variable {z u a b H B : ℝ}

def openRate (z u a b B H : ℝ) :=
  1/2 + (817/1000)*a + (factor u + loadPair b a B * (1/(6*q z))) * b + H + b*H

theorem one_edge (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) (hB : total (balance z u i j x) ≤ H)
    (hfi : Isotropic (single i j x)) (hfj : Isotropic (single j i x))
    (hyi : Filled i y) (hyj : Clear j y) :
    total (bill z u i j x y) ≤ openRate z u a b B H * total y := by
  have hq := q_pos hz
  have ha := (total_nonneg _).trans hi
  have hb := (total_nonneg _).trans hj
  have hp' := (total_nonneg _).trans hp
  have hn : 0 ≤ factor u + loadPair b a B * (1/(6*q z)) := by
    have := (factor_le hu hu').1
    unfold loadPair
    positivity
  have hL := (joint_hop hz h (single_filled i j x) (single_clear i j x) hyi hyj hfi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (total_nonneg _))
  have hd := direct_pair (B:=B) hz hu hu' h.symm hj hi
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
      (mul_le_mul_of_nonneg_right hB (total_nonneg _))) (total_nonneg _) hb)
  rw [free_formula hz h hx u hyi hyj]
  let v := single j i x
  have e (U V : Poly R) :
      U + V - (balance z u i j x * y - v*(returnPart z i j x * y)) =
      U + (V - (credit u:ℂ) • (v*y)) -
        (balance z u i j x * y - v*(balance z u i j x * y)) := by
    simp only [balance,add_mul,smul_mul_assoc,one_mul,mul_add,mul_smul_comm]
    abel
  rw [e]
  exact (total_sub _ _).trans ((add_le_add ((total_add _ _).trans (add_le_add
    ((total_sub _ _).trans (add_le_add (pair_singleL hz h hyi hyj).2.2 hL)) hD))
    ((total_sub _ _).trans (add_le_add ht hR))).trans_eq (by unfold openRate; ring))

end Bilayer.Triplet.Cluster.Spin
