module

public import Bilayer.Paths.Clean

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # An open edge without either type of transfer -/

variable {a b m r H v l : ℝ} {d : Poly R}

theorem extra_fee (hz : 0 < z) (hq : 2/9 ≤ q z)
    (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hl : 0 ≤ l) :
    l*(7*v/32) ≤ Spin.factor u * (l*stake z v) + (1/(6*q z)) * (l*stake z v) := by
  have hq' := q_pos hz
  have hf : 9/16 ≤ Spin.factor u := by unfold Spin.factor; linarith
  have he : 1/8 ≤ q z * Spin.factor u := by
    nlinarith only [mul_le_mul hq hf (by norm_num) hq'.le]
  have h₀ : (1/(6*q z)) * stake z v = v/8 := by unfold stake; field_simp; ring
  rw [mul_left_comm _ l (stake z v),mul_left_comm (1/(6*q z)),h₀,stake]
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg hl hv)]

theorem without_hop (hz : 0 < z) (hq₀ : 2/9 ≤ q z)
    (hm : 0 ≤ m) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hv : 0 ≤ v) (hl : 0 ≤ l) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B) (hB : total (balance z u i j x) ≤ H)
    (hfi : Isotropic (single i j x)) (hfj : Isotropic (single j i x))
    (hb₀ : total (single j i x) ≤ b - m*stake z u - l*stake z v)
    (hr : total (single j i x + d) ≤ b - (r+m)*stake z u - l*stake z v)
    (hd : Filled j d) (hd' : Clear i d) (hrj : Isotropic (single j i x + d))
    (hyi : Filled i y) (hyj : Clear j y) :
    total (bill z u i j x y - outerPart z i j d y - pairOp z i j y) ≤
      (openRate z u a b B H - (r*u/8 + m*(7*u/32)) - 1/2 - l*(7*v/32)) * total y := by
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
  have trans (P U V W R : Poly R) : P - U + V - W - R - P = -U + (V - R) - W := by abel
  rw [e,trans]
  have hfee := mul_le_mul_of_nonneg_right (extra_fee hz hq₀ hu' hv hl) (total_nonneg y)
  have hf := mul_le_mul_of_nonneg_right (open_refund hz hq₀ hu hu' hm b B a r) (total_nonneg y)
  refine (total_sub _ _).trans ((add_le_add ((total_add _ _).trans (add_le_add
    ((total_neg _).le.trans hL) hD))
    ((total_sub _ _).trans (add_le_add ht hR))).trans ?_)
  unfold openRate
  linarith only [hf,hfee]

end Bilayer.Triplet.Cluster.Paths
