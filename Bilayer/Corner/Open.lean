module

public import Bilayer.Corner.Reserve

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # The return from an open edge after extracting pure moves -/

variable {a b b₀ c : ℝ} {d : Poly R}

/-- The free part at occupied i and empty j. In the inverse the argument j comes first. -/
theorem open_extract (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (h : j ≠ i)
    (hj : total (single j i x) ≤ b) (hi : total (single i j x) ≤ a)
    (hp : total (joint j i x + deposit z u j i) ≤ B)
    (hb₀ : total (single j i x) ≤ b₀)
    (hr : total (single j i x + d) ≤ c)
    (hd : Filled j d) (hd' : Clear i d)
    (hfj : Isotropic (single j i x)) (hrj : Isotropic (single j i x + d))
    (hyj : Clear j y) (hyi : Filled i y) :
    total (localInverse j i x * pairOp z j i (single j i x * y) -
      (credit u:ℂ) • (single j i x * y) - outerPart z i j d y) ≤
      (Spin.factor u * b₀ + (loadPair b a B - 1) * (1/(6*q z)) * b + (1/(6*q z)) * c) * total y := by
  have hq := q_pos hz
  have ha := (total_nonneg _).trans hi
  have hb := (total_nonneg _).trans hj
  have hp' := (total_nonneg _).trans hp
  have he : 0 ≤ loadPair b a B - 1 := by
    unfold loadPair
    linarith [mul_nonneg ha hb]
  let v := single j i x
  have vj : Filled j v := single_filled j i x
  have vi : Clear i v := single_clear j i x
  have vsj : Filled j (v + d) := by rw [Filled,map_add,vj,hd]
  have vsi : Clear i (v + d) := by rw [Clear,map_add,vi,hd',add_zero]
  obtain ⟨hs,_,_,_⟩ := pair_double hz h (vj.mul y) (hyi.mul_right v)
  have m₀ := (match_prod hz h vj vi hfj hyj hyi).1
  have m₁ := (match_prod hz h vsj vsi hrj hyj hyi).1
  have H₀ := (total_mul _ _).trans (mul_le_mul (inverse_small hj hi hp) (m₀.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity))
      (total_nonneg _))) (total_nonneg _) he)
  have H₁ := m₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (by positivity)) (total_nonneg _))
  have H₂ := (direct_bound hu hu' h vj vi hyj hyi hfj).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb₀ (factor_le hu hu').1) (total_nonneg _))
  let t := pairOp z j i (v*y)
  have eq : localInverse j i x * t - (credit u:ℂ) • (v*y) - outerPart z i j d y =
      (localInverse j i x - deposit z u j i - 1) * away j t +
      away j (pairOp z j i ((v+d)*y)) + direct u j i (v*y) := by
    conv_lhs => rw [← split_hit j t,mul_add,inverse_both (filled_hit _ _) hs]
    rw [sub_mul,one_mul,sub_mul,add_mul,map_add,map_add,direct_eq hz h (vj.mul y) (hyi.mul_right v),
      recoil,outerPart]
    unfold t
    abel
  rw [eq]
  exact (total_add _ _).trans ((add_le_add ((total_add _ _).trans (add_le_add H₀ H₁))
    H₂).trans_eq (by ring))

end Bilayer.Triplet.Cluster.Corner
