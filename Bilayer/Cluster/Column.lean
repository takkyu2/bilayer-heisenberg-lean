module

public import Bilayer.Cluster.Sizes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # One occupied endpoint or two occupied endpoints -/

def free (z u a b p H : ℝ) :=
  1/2 + (817/1000)*a + mixCost z b a p * b + H + b*(H+credit u)

variable {z u a b c p H : ℝ} {i j : R} {x y : Poly R}

theorem free_formula (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1) (u : ℝ)
    (hyi : Filled i y) (hyj : Clear j y) :
    bill z u i j x y =
      pairOp z i j y -
        (single i j x * pairOp z i j y + pairOp z i j (single i j x) * y) +
        localInverse i j x * pairOp z i j (single j i x * y) -
        (balance z u i j x * y - single j i x * (returnPart z i j x * y)) := by
  obtain ⟨_,hl,_⟩ := pair_singleL hz h hyi hyj
  rw [bill_eq,fluct_eq,hyi,hyj,add_zero,hat_left hz h hx hyi,inverse_left (hyi.mul_right _),
    balance,add_mul,smul_mul_assoc,one_mul,(pair_local hz i j).localize hx,localFactor_left hyi,
    map_add,mul_add,inverse_right hl]
  abel

theorem bill_single (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x) ≤ p) (hB : total (balance z u i j x) ≤ H)
    (hfi : Isotropic (single i j x)) (hfj : Isotropic (single j i x))
    (hyi : Filled i y) (hyj : Clear j y) :
    total (bill z u i j x y) ≤ free z u a b p H * total y := by
  have hq := q_pos hz
  have ha := (total_nonneg _).trans hi
  have hb := (total_nonneg _).trans hj
  have hp' := (total_nonneg _).trans hp
  have hn : 0 ≤ mixCost z b a p := by unfold mixCost loadPair; positivity
  have hL := (joint_hop hz h (single_filled i j x) (single_clear i j x) hyi hyj hfi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi (by norm_num)) (total_nonneg _))
  have hd := inverse_match (p:=p) hz h.symm hj hi (by rw [joint_symm hx]; exact hp)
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
    ((total_sub _ _).trans (add_le_add ht hR))).trans_eq (by unfold free; ring))

theorem internal_formula (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1) (u : ℝ)
    (hyi : Filled i y) (hyj : Filled j y) :
    bill z u i j x y =
      hit i (pairOp z i j y) + localInverse i j x * away i (pairOp z i j y) -
        balance z u i j x * y - (credit u:ℂ) • y := by
  obtain ⟨_,hl,_⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  have hb := (pair_double hz h hyi hyj).1
  rw [bill_eq,fluct_eq,hat_left hz h hx hyi,hl.mul_zero hyj,zero_add,
    inverse_both (hyi.mul_right _) (hyj.mul_right _),hyi,hyj,smul_add,
    balance,add_mul,smul_mul_assoc,one_mul,(pair_local hz i j).localize hx,
    localFactor_left hyi,(single_filled _ _ _).mul_zero hyj,add_zero]
  conv_lhs =>
    rw [← split_hit i (pairOp z i j y),mul_add,inverse_both (filled_hit _ _) hb]
  abel

theorem bill_internal (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x) ≤ p) (hB : total (balance z u i j x) ≤ H)
    (hyi : Filled i y) (hyj : Filled j y) :
    total (bill z u i j x y) ≤
      1/2 * total (scatt i j y) + loadPair a b p * (1/(2*z^2) * total (tracePair i j y)) +
      (H+credit u) * total y := by
  have hc : 0 ≤ credit u := by unfold credit; positivity
  have ht := (total_mul _ y).trans (mul_le_mul_of_nonneg_right hB (total_nonneg _))
  have hL := (total_mul _ (away i (pairOp z i j y))).trans
    (mul_le_mul_of_nonneg_right (inverse_bound hi hj hp) (total_nonneg _))
  rw [total_return hz h hyi hyj] at hL
  rw [internal_formula hz h hx u hyi hyj]
  refine (total_sub _ _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  exact (add_le_add ((total_sub _ _).trans (add_le_add ((total_add _ _).trans
    (add_le_add (total_scatter hz h hyi hyj).le hL)) ht)) le_rfl).trans_eq (by ring)

end Bilayer.Triplet.Cluster
