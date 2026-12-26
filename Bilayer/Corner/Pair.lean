module

public import Bilayer.Corner.Basic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # Cancellation between internal and free edges -/

theorem diagonal (h : i ≠ j) (hx : Lies M x) (hi : i ∈ M) (hj : j ∈ M) :
    total (x - metric i j * tracePair i j x) ≤ total x + Real.sqrt 3 / 3 * total (tracePair i j x) := by
  have hm : {i,j} ∪ (M.erase i).erase j = M := by
    ext l
    by_cases hl : l = i
    · simp [hl,hi]
    by_cases hl' : l = j
    · simp [hl',hj]
    simp [hl,hl']
  have ht := (lies_metric i j).mul (lies_trace hx i j)
  rw [hm] at ht
  rw [(hx.sub ht).total,hx.total,(lies_trace hx i j).total]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hq := amp_trace h x
  apply le_of_sq_le_sq _ (by have := amp_nonneg x; have := amp_nonneg (tracePair i j x); positivity)
  rw [scatter_sq h]
  nlinarith only [congrArg (fun t : ℝ => t * amp (tracePair i j x)^2) hs,
    mul_le_mul_of_nonneg_right hq (amp_nonneg (tracePair i j x))]

theorem trace_budget (h : i ≠ j) (hx : Lies M x) :
    Real.sqrt 3 / 3 * total (tracePair i j x) ≤ total x := by
  rw [hx.total,(lies_trace hx i j).total]
  calc
    _ ≤ Real.sqrt 3 / 3 * (Real.sqrt 3 * amp x) :=
      mul_le_mul_of_nonneg_left (amp_trace h _) (by positivity)
    _ = _ := by
      rw [div_mul_eq_mul_div,← mul_assoc,← sq,Real.sq_sqrt (by norm_num)]
      ring

end Bilayer.Triplet.Cluster.Corner
