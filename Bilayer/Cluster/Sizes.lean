module

public import Bilayer.Cluster.Symmetric
public import Bilayer.Cluster.Simpson

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Bounds at a reference polynomial -/

def stake (z u : ℝ) := 3 * q z * u / 4
def loadPair (a b c : ℝ) := 1+a+b+(c+a*b)
def dropPair (z a b c : ℝ) := (c + a*b/3)/(2*q z)
def mixCost (z a b c : ℝ) := 289/500 + loadPair a b c * (1/(6*q z))

variable {z u a b c p : ℝ} {i j : R} {x y : Poly R}

theorem deposit_total (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) :
    total (deposit z u i j) = stake z u := by
  rw [deposit,total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    seed_total hz h,stake]
  ring

theorem inverse_bound (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x) ≤ p) :
    total (localInverse i j x) ≤ loadPair a b p := by
  have hM := (total_mul _ _).trans (mul_le_mul hi hj (total_nonneg _) ((total_nonneg _).trans hi))
  rw [inverse_pair,reverseDouble]
  refine (total_add _ _).trans (add_le_add ((total_sub _ _).trans ?_)
    ((total_sub _ _).trans ((add_le_add hM hp).trans_eq (add_comm _ _))))
  exact add_le_add ((total_sub _ _).trans (add_le_add total_one.le hi)) hj

theorem balance_le (hz : 0 < z) (h : i ≠ j) (hi : total (single i j x) ≤ a)
    (hj : total (single j i x) ≤ b) (hb : total (joint i j x + deposit z u i j) ≤ c)
    (hx : Isotropic (single i j x)) :
    total (balance z u i j x) ≤ dropPair z a b c := by
  have hq := q_pos hz
  have hs := (total_nonneg _).trans hi
  have hi' : Filled i (deposit z u i j) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz h).1]
  have hj' : Filled j (deposit z u i j) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz h).2.1]
  obtain ⟨hf,hg⟩ := joint_filled i j x
  have h₁ := (pair_double hz h (hf.add hi') (hg.add hj')).2.2.1.trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have h₂ := (match_prod hz h (single_filled i j x) (single_clear i j x)
    hx (single_clear j i x) (single_filled j i x)).1
  have h₃ := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity))
    hj (total_nonneg _) (by positivity))
  rw [balance,returnPart,double,← deposit_down hz u h,← map_add,← map_add,
    add_right_comm, map_add, map_add]
  refine (total_add _ _).trans ((add_le_add h₁ h₃).trans_eq ?_)
  unfold dropPair; ring

theorem return_le (hu : 0 ≤ u) (hd : total (balance z u i j x) ≤ c) :
    total (returnPart z i j x) ≤ c + credit u := by
  have hc : 0 ≤ credit u := by unfold credit; positivity
  have he : returnPart z i j x = balance z u i j x - (credit u:ℂ) • (1:Poly R) := by
    rw [balance,add_sub_cancel_right]
  rw [he]
  refine (total_sub _ _).trans (add_le_add hd ?_)
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,total_one,mul_one]

theorem inverse_match (hz : 0 < z) (h : i ≠ j)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b) (hp : total (joint i j x) ≤ p)
    (v w : Poly R) (vi : Filled i v) (vj : Clear j v) (hv : Isotropic v)
    (wi : Clear i w) (wj : Filled j w) :
    total (localInverse i j x * pairOp z i j (v*w)) ≤ mixCost z a b p * total v * total w := by
  obtain ⟨hb,_,_,_⟩ := pair_double hz h (vi.mul w) (wj.mul_right v)
  obtain ⟨ha,hc⟩ := match_prod hz h vi vj hv wi wj
  have hs := (total_nonneg _).trans hi
  have hb' := (total_nonneg _).trans hj
  have hp' := (total_nonneg _).trans hp
  have he : 0 ≤ loadPair a b p := by unfold loadPair; positivity
  let u := pairOp z i j (v*w)
  have eq : localInverse i j x * u = localInverse i j x * away i u + hit i u := by
    conv_lhs => rw [← split_hit i u,mul_add,inverse_both (filled_hit _ _) hb]
  rw [eq]
  exact (total_add _ _).trans ((add_le_add ((total_mul _ _).trans
    (mul_le_mul (inverse_bound hi hj hp) ha (total_nonneg _) he)) hc).trans_eq
      (by unfold mixCost loadPair; ring))

end Bilayer.Triplet.Cluster
