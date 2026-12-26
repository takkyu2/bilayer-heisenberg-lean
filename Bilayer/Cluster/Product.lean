module

public import Bilayer.Cluster.EdgeBound

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Improved edge constants when one factor is invariant -/

def Isotropic (x : Poly R) : Prop := paint x = x ∧ EvenColors x

variable {x y : Poly R} {z : ℝ} {i j : R} {M N : Finset R}

theorem Isotropic.restrict (hx : Isotropic x) (M : Finset R) : Isotropic (slab M x) :=
  ⟨paint_slab hx.1 _,hx.2.slice _⟩

theorem isotropic_single {n : ℕ} (i j : Rung n) (z : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Isotropic (single i j (scaled z n t)) :=
  ⟨paint_single _ _ _ ht,(even_scaled _ _ ht).single _ _⟩

theorem pair_pure (hz : 0 < z) (h : i ≠ j)
    (hm : Lies M x) (hn : Lies N y) (hi : Filled i x) (hj : Clear j x)
    (hx : Isotropic x) (hi' : Clear i y) (hj' : Filled j y) :
    let v := pairOp z i j (x*y)
    total (away i v) ≤ 1/(6*q z) * total x * total y ∧
    total (hit i v) ≤ (289/500) * total x * total y := by
  have hf := hi.mul y
  have hg := hj'.mul_right x
  have hq := q_pos hz
  by_cases hd : Disjoint M N
  · change _ ∧ _
    constructor
    · rw [total_return hz h hf hg,(lies_trace (hm.mul hn) i j).total,
        amp_trace_prod h hm hn hd hi hj hi' hj' hx.2 hx.1,hm.total,hn.total,q]
      apply le_of_eq
      field_simp
      ring
    rw [total_scatter hz h hf hg,(lies_scatt (hm.mul hn) hf hg).total,hm.total,hn.total]
    have he := scatt_sq h (x*y)
    rw [amp_trace_prod_sq h hm hn hd hi hj hi' hj' hx.2 hx.1,amp_mul hm hn hd,mul_pow] at he
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (by positivity) (amp_nonneg _)) (amp_nonneg _))
    rw [mul_pow,he]
    nlinarith [mul_nonneg (sq_nonneg (amp x)) (sq_nonneg (amp y))]
  simp only [hm.mul_zero hn hd,map_zero,total_zero]
  exact ⟨mul_nonneg (mul_nonneg (by positivity) (total_nonneg _)) (total_nonneg _),
    mul_nonneg (mul_nonneg (by positivity) (total_nonneg _)) (total_nonneg _)⟩

theorem total_pair_columns (W : Op R) (x y : Poly R) {c : ℝ}
    (h : ∀ M N : Finset R, total (W (slab M x * slab N y)) ≤ c * total (slab M x) * total (slab N y)) :
    total (W (x*y)) ≤ c * total x * total y := by
  conv_lhs => rw [← sum_slab x,← sum_slab y,sum_mul,map_sum]
  conv_rhs => rw [← sum_total_slab x,mul_sum,sum_mul,← sum_total_slab y]
  refine (total_sum _ _).trans (sum_le_sum fun M _ => ?_)
  rw [mul_sum,map_sum,mul_sum]
  exact (total_sum _ _).trans (sum_le_sum fun N _ => h M N)

theorem match_prod (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Clear j x)
    (hx : Isotropic x) (hi' : Clear i y) (hj' : Filled j y) :
    let v := pairOp z i j (x*y)
    total (away i v) ≤ 1/(6*q z) * total x * total y ∧
    total (hit i v) ≤ (289/500) * total x * total y := by
  have hd (M N : Finset R) := pair_pure hz h (lies_slab M x) (lies_slab N y)
    (filled_slab hi M) (clear_slab hj M) (hx.restrict M) (clear_slab hi' N) (filled_slab hj' N)
  exact ⟨total_pair_columns (away i ∘ₗ pairOp z i j) x y (fun M N => (hd M N).1),
    total_pair_columns (hit i ∘ₗ pairOp z i j) x y (fun M N => (hd M N).2)⟩

end Bilayer.Triplet.Cluster
