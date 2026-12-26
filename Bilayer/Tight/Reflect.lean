module

public import Bilayer.Diagram.Three

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {x y : Poly R} {M : Finset R} {z u a b B H : ℝ}

/-! # Keeping the nearest-pair term inside the scattering matrix

The trace followed by pair creation has eigenvalues 3 and 0.
Subtracting two thirds of it from the identity is an isometry.
-/

def reflectPair (i j : R) : Op R :=
  LinearMap.id - (2/3:ℂ) • (create (metric i j) ∘ₗ tracePair i j)

theorem reflectPair_apply (i j : R) (x : Poly R) :
    reflectPair i j x = x - (2/3:ℂ) • (metric i j * tracePair i j x) := rfl

theorem amp_reflectPair (h : i ≠ j) (x : Poly R) :
    amp (reflectPair i j x) = amp x := by
  let v := tracePair i j x
  have hi : Clear i v := by rw [show v = _ from trace_swap i j x]; exact clear_trace _ _ _
  have hj : Clear j v := clear_trace _ _ _
  have h₁ : form (metric i j * v) x = form v v := form_trace _ _ _ _
  have h₂ : form x (metric i j * v) = form v v := by rw [form_comm,h₁,← form_comm]
  apply (sq_eq_sq₀ (amp_nonneg _) (amp_nonneg _)).mp
  rw [reflectPair_apply,sub_eq_add_neg,← neg_smul,amp_add_sq,amp_smul,mul_pow,
    metric_sq h hi hj,form_smul_right,h₂,form_self]
  norm_num [Complex.mul_re]
  rw [← Complex.ofReal_pow,Complex.ofReal_re]
  ring

theorem lies_reflectPair (hx : Lies M x) (hi : Filled i x) (hj : Filled j x) :
    Lies M (reflectPair i j x) := by
  by_cases he : x = 0
  · rw [he,map_zero]; exact lies_zero _
  have h₁ : i ∈ M := by
    by_contra hn
    exact he ((show hit i x = x from hi).symm.trans (hx.clear hn))
  have h₂ : j ∈ M := by
    by_contra hn
    exact he ((show hit j x = x from hj).symm.trans (hx.clear hn))
  have hm : {i,j} ∪ (M.erase i).erase j = M := by
    ext l
    by_cases hl : l = i
    · simp [hl,h₁]
    by_cases hl' : l = j
    · simp [hl',h₂]
    simp [hl,hl']
  rw [reflectPair_apply]
  refine hx.sub (Lies.smul ?_ _)
  exact hm ▸ (lies_metric i j).mul (lies_trace hx i j)

theorem total_reflectPair (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    total (reflectPair i j x) ≤ total x := by
  conv_rhs => rw [← one_mul (total x)]
  refine total_columns _ _ fun M => ?_
  rw [(lies_reflectPair (lies_slab M _) (filled_slab hi M) (filled_slab hj M)).total,
    amp_reflectPair h,(lies_slab M _).total,one_mul]

end Bilayer.Triplet.Cluster
