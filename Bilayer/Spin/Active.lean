module

public import Bilayer.Spin.Test

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # An internal edge after combining the return and the exchange -/

def active (u : ℝ) (i j : R) (x : Poly R) :=
  (1/4:ℂ) • scatt i j x + ((u/16:ℝ):ℂ) • (metric i j * tracePair i j x)

variable {z u : ℝ}

theorem twice_active (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) (u : ℝ) :
    recoil z u i j x = active u i j x + active u j i x := by
  have hz' : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [recoil,pair_hit hz h hi hj,pair_return hz h hi hj,deposit,seed_metric hz h,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul (-(z:ℂ)^2/2),
    show (-(z:ℂ)^2/2)*(-1/(2*(z:ℂ)^2)) = 1/4 by field_simp; norm_num,
    active,active,scatt_apply j i,Equiv.swap_comm j i,scatt_apply i j,trace_swap j i,metric_swap j i]
  push_cast
  module

theorem lies_loop (hx : Lies M x) (hi : i ∈ M) (hj : j ∈ M) :
    Lies M (metric i j * tracePair i j x) := by
  have h₁ := lies_scatt hx (hx.filled hi) (hx.filled hj)
  have h₂ := lies_pull hx (Equiv.swap i j)
  have he : M.map (Equiv.swap i j).toEmbedding = M := by
    ext k
    rw [mem_map_equiv]
    by_cases hk : k = i
    · simp [hk,hj,hi]
    by_cases hl : k = j
    · simp [hl,hj,hi]
    simp [Equiv.swap_apply_of_ne_of_ne hk hl]
  rw [he] at h₂
  rw [← sub_sub_cancel (pull (Equiv.swap i j) x) (metric i j * tracePair i j x)]
  exact h₂.sub h₁

theorem lies_active (hx : Lies M x) (hi : i ∈ M) (hj : j ∈ M) (u : ℝ) :
    Lies M (active u i j x) :=
  ((lies_scatt hx (hx.filled hi) (hx.filled hj)).smul _).add ((lies_loop hx hi hj).smul _)

theorem active_le (hij : i ≠ j) (hu : 0 ≤ u) (hu' : u ≤ 1) (x : Poly R) :
    amp (active u i j x) ≤ amp x := by
  have hx := amp_nonneg x
  have ht := pow_le_pow_left₀ (amp_nonneg _) (amp_trace hij x) 2
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at ht
  have hs : amp (scatt i j x) ≤ 2*amp x := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [scatt_sq hij]
    nlinarith
  have hq : amp (metric i j * tracePair i j x) ≤ 3*amp x := by
    apply le_of_sq_le_sq _ (by positivity)
    have hi : Clear i (tracePair i j x) := by rw [trace_swap]; exact clear_trace _ _ _
    rw [metric_sq hij hi (clear_trace _ _ _)]
    nlinarith
  unfold active
  refine (amp_add _ _).trans ?_
  rw [amp_smul,amp_smul,norm_div,norm_one,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  nlinarith [mul_le_mul hu' hq (amp_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)]

theorem form_add (x y w : Poly R) : form (x+y) w = form x w + form y w := by
  simp [form,add_mul,sum_add_distrib]

theorem active_form (i j : R) (x : Poly R) (u : ℝ) :
    (form (active u i j x) x).re = (1/4)*(form (scatt i j x) x).re +
      u/16*amp (tracePair i j x)^2 := by
  rw [active,form_add,form_smul_left,form_smul_left,form_trace,amp_sq_eq]
  rw [show (1/4:ℂ) = (↑(1/4:ℝ)) by norm_num,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]

end Bilayer.Triplet.Cluster.Spin
