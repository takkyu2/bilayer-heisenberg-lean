module

public import Bilayer.Triplet.Uniform

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Bounds for all colours of an arbitrary test vector

The random colour in the product estimate always comes from the exact
singlet. No rotational symmetry is imposed on a putative excited vector. -/

variable {s p z : ℝ} {i j : R} {x y : Poly R}

def sharedCost (z s p : ℝ) := 2/3 + expMass s p * (1/(6*z^2))
def fall (z s p : ℝ) := (p + s^2/3)/(2*z^2)
def oneCost (z s p : ℝ) := 1/2 + s + sharedCost z s p*s + (1+s)*fall z s p
def twoCost (z s p : ℝ) := doubleCost z s p + fall z s p

theorem inverse_match (hz : 0 < z) (h : i ≠ j) (hi : total (single i j x) ≤ s)
    (hj : total (single j i x) ≤ s) (hp : total (joint i j x) ≤ p)
    (v w : Poly R) (vi : Filled i v) (vj : Clear j v) (hv : paint v = v)
    (wi : Clear i w) (wj : Filled j w) :
    total (localInverse i j x * pairOp z i j (v*w)) ≤ sharedCost z s p * total v * total w := by
  obtain ⟨hb,_,_,_⟩ := pair_double hz h (vi.mul w) (wj.mul_right v)
  obtain ⟨ha,hc⟩ := match_prod hz h vi vj hv wi wj
  have hs := (total_nonneg _).trans hi
  have hp' := (total_nonneg _).trans hp
  have he : 0 ≤ expMass s p := by unfold expMass; positivity
  let u := pairOp z i j (v*w)
  have eq : localInverse i j x * u = localInverse i j x * away i u + hit i u := by
    conv_lhs => rw [← split_hit i u,mul_add,inverse_both (filled_hit _ _) hb]
  rw [eq]
  exact (total_add _ _).trans ((add_le_add ((total_mul _ _).trans
    (mul_le_mul (inverse_bound hi hj hp) ha (total_nonneg _) he)) hc).trans_eq
      (by unfold sharedCost expMass; ring))

theorem fall_le (hz : 0 < z) (h : i ≠ j) (hi : total (single i j x) ≤ s)
    (hj : total (single j i x) ≤ s) (hp : total (joint i j x) ≤ p)
    (hx : paint (single i j x) = single i j x) :
    total (returnPart z i j x) ≤ fall z s p := by
  have hs := (total_nonneg _).trans hi
  obtain ⟨hf,hg⟩ := joint_filled i j x
  have h₁ := (pair_double hz h hf hg).2.2.1.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have h₂ := (match_prod hz h (single_filled i j x) (single_clear i j x)
    hx (single_clear j i x) (single_filled j i x)).1
  have h₃ := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity))
    hj (total_nonneg _) (by positivity))
  rw [returnPart,double,map_add,map_add]
  refine (total_add _ _).trans ((add_le_add h₁ h₃).trans_eq ?_)
  unfold fall; ring

theorem dressed_one_bound (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hy : paint (single j i x) = single j i x)
    (hyi : Filled i y) (hyj : Clear j y) :
    total (dressed (pairOp z i j) x y) ≤ ((1+s)/2 + sharedCost z s p*s) * total y := by
  obtain ⟨_,hl,hl'⟩ := pair_singleL hz h hyi hyj
  have hs := (total_nonneg _).trans hi
  have hp' := (total_nonneg _).trans hp
  have hn : 0 ≤ sharedCost z s p := by unfold sharedCost expMass; positivity
  have hL := (inverse_right_bound hl hi).trans (mul_le_mul_of_nonneg_left hl' (by positivity))
  have hd := inverse_match (p:=p) hz h.symm hj hi (by rw [joint_symm hx]; exact hp)
    _ _ (single_filled j i x) (single_clear j i x) hy hyj hyi
  have hD := hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hn) (total_nonneg _))
  have he : localInverse j i x = localInverse i j x := by
    rw [inverse_pair j i x,inverse_pair i j x,reverseDouble,reverseDouble,
      joint_symm hx j i,mul_comm (single j i x)]
    abel
  rw [he,pair_swap h.symm] at hD
  rw [(pair_local hz i j).localize hx,localFactor_left hyi,map_add,mul_add]
  exact (total_add _ _).trans ((add_le_add hL hD).trans_eq (by ring))

theorem sparse_cost (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p)
    (hfi : paint (single i j x) = single i j x)
    (hfj : paint (single j i x) = single j i x)
    (hyi : Filled i y) (hyj : Clear j y) :
    total (fluct (pairOp z i j) x y) ≤ oneCost z s p * total y := by
  have hs := (total_nonneg _).trans hi
  obtain ⟨_,_,hl⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  have hL := (total_mul _ y).trans (mul_le_mul_of_nonneg_right
    (hl.trans (mul_le_mul_of_nonneg_left hi (by norm_num))) (total_nonneg _))
  have hR := (inverse_left_bound (hyi.mul_right (returnPart z i j x)) hj).trans
    (mul_le_mul_of_nonneg_left ((total_mul _ _).trans
      (mul_le_mul_of_nonneg_right (fall_le hz h hi hj hp hfi) (total_nonneg _))) (by positivity))
  rw [fluct_eq,hat_left hz h hx hyi]
  exact (total_sub _ _).trans ((add_le_add (dressed_one_bound hz h hx hi hj hp hfj hyi hyj)
    ((total_add _ _).trans (add_le_add hL hR))).trans_eq (by unfold oneCost; ring))

theorem dense_cost (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hfi : paint (single i j x) = single i j x)
    (hyi : Filled i y) (hyj : Filled j y) :
    total (fluct (pairOp z i j) x y) ≤ twoCost z s p * total y := by
  obtain ⟨_,hl,_⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  rw [fluct_eq,hat_left hz h hx hyi,hl.mul_zero hyj,zero_add,
    inverse_both (hyi.mul_right _) (hyj.mul_right _),twoCost,add_mul]
  exact (total_sub _ _).trans (add_le_add (dressed_double hz h hx hi hj hp hyi hyj)
    ((total_mul _ _).trans (mul_le_mul_of_nonneg_right (fall_le hz h hi hj hp hfi) (total_nonneg _))))

theorem coloured_cost (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p)
    (hfi : paint (single i j x) = single i j x)
    (hfj : paint (single j i x) = single j i x) {K : ℝ}
    (h₁ : oneCost z s p ≤ K) (h₂ : twoCost z s p ≤ 2*K) (y : Poly R) :
    total (fluct (pairOp z i j) x y) ≤ K * (total (hit i y) + total (hit j y)) := by
  refine double_hit_bound (fun _ a b => (pair_local hz i j).fluct_vanish a b x) ?_ ?_ ?_ y
  · exact fun w wi wj => (sparse_cost hz h hx hi hj hp hfi hfj wi wj).trans
      (mul_le_mul_of_nonneg_right h₁ (total_nonneg _))
  · intro w wj wi
    rw [pair_swap h]
    rw [joint_symm hx] at hp
    exact (sparse_cost hz h.symm hx hj hi hp hfj hfi wj wi).trans
      (mul_le_mul_of_nonneg_right h₁ (total_nonneg _))
  · exact fun w wi wj => (dense_cost hz h hx hi hj hp hfi wi wj).trans
      (mul_le_mul_of_nonneg_right h₂ (total_nonneg _))

end Bilayer.Triplet
