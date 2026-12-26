module

public import Bilayer.Spin.Direct

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # Extension to all supports -/

variable {z u a b B : ℝ}

theorem direct_pure (hu : 0 ≤ u) (hu' : u ≤ 1/4) (h : i ≠ j)
    (hm : Lies M x) (hn : Lies D y)
    (hi : Filled i x) (hj : Clear j x) (hi' : Clear i y) (hj' : Filled j y)
    (hx : Isotropic x) :
    total (direct u i j (x*y)) ≤ factor u * total x * total y := by
  obtain ⟨hp,hf⟩ := factor_le hu hu'
  have ht : 0 ≤ factor u * total x * total y :=
    mul_nonneg (mul_nonneg hp (total_nonneg _)) (total_nonneg _)
  by_cases hd : Disjoint M D
  swap
  · rwa [hm.mul_zero hn hd,map_zero,total_zero]
  by_cases he : x*y = 0
  · rwa [he,map_zero,total_zero]
  have hl := hm.mul hn
  have h₁ := hi.mul y
  have h₂ := hj'.mul_right x
  have hi₀ : i ∈ M ∪ D := by
    by_contra h₀
    exact he ((show hit i (x*y) = x*y from h₁).symm.trans (hl.clear h₀))
  have hj₀ : j ∈ M ∪ D := by
    by_contra h₀
    exact he ((show hit j (x*y) = x*y from h₂).symm.trans (hl.clear h₀))
  have hl' : Lies (M∪D) (direct u i j (x*y)) := by
    rw [direct_apply]
    exact (((lies_scatt hl h₁ h₂).smul _).add
      ((lies_loop hl hi₀ hj₀).smul _)).sub (hl.smul _)
  have ht' := amp_trace_prod_sq h hm hn hd hi hj hi' hj' hx.2 hx.1
  rw [← mul_pow,← amp_mul hm hn hd] at ht'
  apply le_of_sq_le_sq _ ht
  rw [hl'.total,direct_norm h hu _ (scatt_centered h hm hn hi hj hi' hj' hx hd) ht',
    hm.total,hn.total,mul_assoc (factor u),← amp_mul hm hn hd,mul_pow]
  exact mul_le_mul_of_nonneg_right hf (sq_nonneg _)

theorem direct_bound (hu : 0 ≤ u) (hu' : u ≤ 1/4) (h : i ≠ j)
    (hi : Filled i x) (hj : Clear j x) (hi' : Clear i y) (hj' : Filled j y)
    (hx : Isotropic x) :
    total (direct u i j (x*y)) ≤ factor u * total x * total y :=
  total_pair_columns (direct u i j) x y (fun M N => direct_pure hu hu' h
    (lies_slab M x) (lies_slab N y) (filled_slab hi M) (clear_slab hj M)
    (clear_slab hi' N) (filled_slab hj' N) (hx.restrict M))

theorem direct_pair (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (h : i ≠ j)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B)
    (v w : Poly R) (vi : Filled i v) (vj : Clear j v) (hv : Isotropic v)
    (wi : Clear i w) (wj : Filled j w) :
    total (localInverse i j x * pairOp z i j (v*w) - (credit u:ℂ) • (v*w)) ≤
      (factor u + loadPair a b B * (1/(6*q z))) * total v * total w := by
  obtain ⟨hb,_,_,_⟩ := pair_double hz h (vi.mul w) (wj.mul_right v)
  have ha := (match_prod hz h vi vj hv wi wj).1
  have hs := (total_nonneg _).trans hi
  have hb' := (total_nonneg _).trans hj
  have hp' := (total_nonneg _).trans hp
  have he : 0 ≤ loadPair a b B := by unfold loadPair; positivity
  let t := pairOp z i j (v*w)
  have eq : localInverse i j x * t - (credit u:ℂ) • (v*w) =
      (localInverse i j x - deposit z u i j) * away i t + direct u i j (v*w) := by
    conv_lhs => rw [← split_hit i t,mul_add,inverse_both (filled_hit _ _) hb]
    rw [sub_mul,direct_eq hz h (vi.mul w) (wj.mul_right v),recoil]
    unfold t
    abel
  rw [eq]
  exact (total_add _ _).trans ((add_le_add ((total_mul _ _).trans
    (mul_le_mul (reduced_inverse hi hj hp) ha (total_nonneg _) he))
    (direct_bound hu hu' h vi vj wi wj hv)).trans_eq (by ring))

end Bilayer.Triplet.Cluster.Spin
