module

public import Bilayer.Corner.Open

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # Refund for a blocked target on an open edge -/

variable {a b m r H : ℝ} {d : Poly R}

theorem open_refund (hz : 0 < z) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hm : 0 ≤ m) (b B a r : ℝ) :
    Spin.factor u * (b - m*stake z u) + (loadPair b a B - 1) * (1/(6*q z)) * b +
      (1/(6*q z)) * (b - (r+m)*stake z u) + (r*u/8 + m*(7*u/32)) ≤
      (Spin.factor u + loadPair b a B * (1/(6*q z))) * b := by
  have hq' := q_pos hz
  have hf : 9/16 ≤ Spin.factor u := by unfold Spin.factor; linarith
  have he : 1/8 ≤ q z * Spin.factor u := by
    nlinarith only [mul_le_mul hq hf (by norm_num) hq'.le]
  have h₀ : (1/(6*q z)) * stake z u = u/8 := by unfold stake; field_simp; ring
  have h₁ := mul_le_mul_of_nonneg_right he (mul_nonneg hm hu)
  rw [mul_sub (1/(6*q z)),mul_left_comm _ (r+m),h₀,stake]
  linarith only [h₁]

theorem open_edge (hz : 0 < z) (hq₀ : 2/9 ≤ q z)
    (hm : 0 ≤ m) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) (hB : total (balance z u i j x) ≤ H)
    (hfi : Isotropic (single i j x)) (hfj : Isotropic (single j i x))
    (hb₀ : total (single j i x) ≤ b - m*stake z u)
    (hr : total (single j i x + d) ≤ b - (r+m)*stake z u)
    (hd : Filled j d) (hd' : Clear i d) (hrj : Isotropic (single j i x + d))
    (hyi : Filled i y) (hyj : Clear j y) :
    total (bill z u i j x y - outerPart z i j d y) ≤
      (openRate z u a b B H - (r*u/8 + m*(7*u/32))) * total y := by
  have hb := (total_nonneg _).trans hj
  have hL := (joint_hop hz h (single_filled i j x) (single_clear i j x) hyi hyj hfi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (total_nonneg _))
  have hD := open_extract (B:=B) hz hu hu' h.symm hj hi
    (by rw [joint_symm hx,deposit_swap h.symm]; exact hp)
    hb₀ hr hd hd' hfj hrj hyj hyi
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
  have trans (U V W R : Poly R) : U + V - W - R = U + (V - R) - W := by abel
  rw [e,trans]
  have hf := mul_le_mul_of_nonneg_right (open_refund hz hq₀ hu hu' hm b B a r) (total_nonneg y)
  refine (total_sub _ _).trans ((add_le_add ((total_add _ _).trans (add_le_add
    ((total_sub _ _).trans (add_le_add (pair_singleL hz h hyi hyj).2.2 hL)) hD))
    ((total_sub _ _).trans (add_le_add ht hR))).trans ?_)
  unfold openRate
  linarith only [hf]

end Bilayer.Triplet.Cluster.Corner
