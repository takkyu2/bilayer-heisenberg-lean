module

public import Bilayer.Corner.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # A share of a first-order hop against a second-order transfer -/

variable {v : ℝ}

def bonus (v t a : ℝ) := (7*v/64)*max (2*Real.sqrt 3*t - 3*a) 0

theorem bonus_nonneg (hv : 0 ≤ v) (t a : ℝ) : 0 ≤ bonus v t a :=
  mul_nonneg (by positivity) (le_max_right _ _)

theorem tangent_gain {a b t : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (he : b^2 = a^2/256 - (v - 3*v^2)/64*t^2) :
    b + bonus v t a ≤ a/16 := by
  have h : a * max (2*Real.sqrt 3*t-3*a) 0 ≤ t^2 := by
    rw [mul_max_of_nonneg _ _ ha.le,max_le_iff,mul_zero]
    refine ⟨?_,sq_nonneg _⟩
    nlinarith only [sq_nonneg (t-a*Real.sqrt 3),
      congrArg (fun s : ℝ => a^2*s) (Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num))]
  have hr : 7*v/8 ≤ v-3*v^2 := by nlinarith
  apply (mul_le_mul_iff_right₀ ha).mp
  unfold bonus
  linarith only [sq_nonneg (a/16-b),he,mul_le_mul_of_nonneg_left h hv,
    mul_le_mul_of_nonneg_right hr (sq_nonneg t)]

theorem against (h : i ≠ j) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hx : Lies M x) (hi : i ∈ M) (hj : j ∈ M) :
    total (((v/8:ℝ):ℂ) • (metric i j * tracePair i j x) - ((1/16:ℝ):ℂ) • x) +
        bonus v (total (tracePair i j x)) (total x) ≤ total x/16 := by
  by_cases hx₀ : x = 0
  · simp [hx₀,bonus,total_zero]
  have hc : Clear i (tracePair i j x) := by rw [trace_swap]; exact clear_trace _ _ _
  have hL := lies_loop hx hi hj
  rw [((hL.smul _).sub (hx.smul _)).total,(lies_trace hx i j).total,hx.total]
  apply tangent_gain (lt_of_le_of_ne (amp_nonneg _) (fun he => hx₀ (amp_eq_zero.mp he.symm))) hv hv'
  rw [shift_sq,amp_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_pow,metric_sq h hc (clear_trace _ _ _),form_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,form_trace,← amp_sq_eq]
  ring

end Bilayer.Triplet.Cluster.Paths
