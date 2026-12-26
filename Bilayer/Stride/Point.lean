module

public import Bilayer.Paths.Sum

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stride
open Function Translation Spin Corner Paths


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # A share of a first-order hop against a second-order transfer -/

variable {v : ℝ}

/-- Tangent at maximal trace, uniform for the allowed step sizes. -/
def refund (v t a : ℝ) := (v/32)*max (9*Real.sqrt 3*t - 15*a) 0

theorem refund_nonneg (hv : 0 ≤ v) (t a : ℝ) : 0 ≤ refund v t a :=
  mul_nonneg (by positivity) (le_max_right _ _)

theorem tangent {a b t : ℝ} (ha : 0 < a) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ht : t ≤ Real.sqrt 3 * a)
    (he : b^2 = a^2/256 - (v - 3*v^2)/64*t^2) :
    b + refund v t a ≤ a/16 := by
  have hc : 0 ≤ v - 3*v^2 := by nlinarith
  rw [refund,mul_max_of_nonneg _ _ (by positivity),add_max,max_le_iff,mul_zero,add_zero]
  refine ⟨?_,le_of_sq_le_sq ?_ (by positivity)⟩
  · let s := Real.sqrt 3*a - t
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    have h₃ := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    have h₀ : 0 ≤ 1-6*v := by linarith
    have h₁ : 0 ≤ 1-30*v := by linarith
    have ht' : t = Real.sqrt 3*a - s := by dsimp [s]; ring
    have hr : a/16 - v/32*(9*Real.sqrt 3*t - 15*a) =
        (1-6*v)*a/16 + 9*v*Real.sqrt 3*s/32 := by
      rw [ht']
      linear_combination (-9*v*a/32)*h₃
    apply le_sub_iff_add_le.mp
    rw [hr]
    refine le_of_sq_le_sq ?_ (by positivity)
    apply sub_nonneg.mp
    rw [he,ht']
    calc
      (0:ℝ) ≤ v*(1-30*v)*Real.sqrt 3*a*s/256 +
          (9*v*Real.sqrt 3*s/32)^2 + (v-3*v^2)*s^2/64 := by positivity
      _ = _ := by linear_combination (-((v-3*v^2)*a^2/64))*h₃
  · rw [he,div_pow,show (16:ℝ)^2 = 256 by norm_num]
    exact sub_le_self _ (mul_nonneg (div_nonneg hc (by norm_num)) (sq_nonneg _))

theorem better (h : i ≠ j) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hx : Lies M x) (hi : i ∈ M) (hj : j ∈ M) :
    total (((v/8:ℝ):ℂ) • (metric i j * tracePair i j x) - ((1/16:ℝ):ℂ) • x) +
        refund v (total (tracePair i j x)) (total x) ≤ total x/16 := by
  by_cases hx₀ : x = 0
  · simp [hx₀,refund,total_zero]
  have hc : Clear i (tracePair i j x) := by rw [trace_swap]; exact clear_trace _ _ _
  have hL := lies_loop hx hi hj
  rw [((hL.smul _).sub (hx.smul _)).total,(lies_trace hx i j).total,hx.total]
  have ht := mul_le_mul_of_nonneg_left (trace_budget h hx) (Real.sqrt_nonneg 3)
  rw [(lies_trace hx i j).total,hx.total,← mul_assoc,← mul_div_assoc,← sq,
    Real.sq_sqrt (by norm_num)] at ht
  norm_num at ht
  apply Stride.tangent (lt_of_le_of_ne (amp_nonneg _) (fun he => hx₀ (amp_eq_zero.mp he.symm))) hv hv' ht
  rw [shift_sq,amp_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_pow,metric_sq h hc (clear_trace _ _ _),form_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul,form_trace,← amp_sq_eq]
  ring

theorem combined (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (hx : Lies M x)
    (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j) (hk : k ∉ M) :
    total (innerPart z i j (deposit z v j k) x - piece i k x) +
      refund v (total (tracePair i j x)) (total x) ≤ total x/16 := by
  have hik := ne_of_mem_of_not_mem hi hk
  have hjk := ne_of_mem_of_not_mem hj hk
  rw [inner_move hz hij hjk (hx.filled hi) (hx.filled hj),Corner.restore hij hik hjk hx hk,piece,
    ← map_smul,← map_smul,← map_sub,Cluster.total_pull]
  exact better hij hv hv' hx hi hj

end Bilayer.Triplet.Cluster.Stride
