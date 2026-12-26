module

public import Bilayer.Spin.Trade

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # A sharper bound for the scattering in an open edge -/

def direct (u : ℝ) (i j : R) : Op R :=
  (1/2:ℂ) • scatt i j + ((u/8:ℝ):ℂ) • (create (metric i j) ∘ₗ tracePair i j) -
    (credit u:ℂ) • LinearMap.id

variable {z u : ℝ}

theorem direct_apply (u : ℝ) (i j : R) (x : Poly R) :
    direct u i j x = (1/2:ℂ) • scatt i j x +
      ((u/8:ℝ):ℂ) • (metric i j * tracePair i j x) - (credit u:ℂ) • x := rfl

theorem direct_eq (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) (u : ℝ) :
    direct u i j x = recoil z u i j x - (credit u:ℂ) • x := by
  rw [twice_active hz h hi hj,direct_apply,active,active,scatt_apply j i,Equiv.swap_comm j i,
    scatt_apply i j,trace_swap j i,metric_swap j i]
  push_cast
  module

theorem trace_scatter (h : i ≠ j) (x : Poly R) :
    (form (scatt i j x) (metric i j * tracePair i j x)).re =
      -2 * amp (tracePair i j x)^2 := by
  have hc : Clear i (tracePair i j x) := by rw [trace_swap]; exact clear_trace _ _ _
  rw [form_comm,Complex.conj_re,scatt_apply,form_sub_right,Complex.sub_re,← amp_sq_eq,
    metric_sq h hc (clear_trace _ _ _),form_trace,trace_trade h,← amp_sq_eq]
  ring

theorem form_real (s t : ℝ) (x y : Poly R) :
    (form ((s:ℂ) • x) ((t:ℂ) • y)).re = s*(t*(form x y).re) := by
  rw [form_smul_left,form_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul]

theorem direct_norm (h : i ≠ j) (hu : 0 ≤ u) (x : Poly R)
    (he : (form (scatt i j x) x).re = 0) (ht : amp (tracePair i j x)^2 = amp x^2/3) :
    amp (direct u i j x)^2 = (1/3-u/12+u^2/8)*amp x^2 := by
  have hc : Clear i (tracePair i j x) := by rw [trace_swap]; exact clear_trace _ _ _
  rw [direct_apply,show (1/2:ℂ) = (↑(1/2:ℝ)) by norm_num,
    shift_sq,amp_add_sq,form_real,trace_scatter h,form_add,Complex.add_re,
    form_smul_left,form_smul_left,Complex.conj_ofReal,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,he,form_trace,← amp_sq_eq,
    amp_smul,amp_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_of_nonneg (by positivity : 0 ≤ u/8),
    mul_pow,mul_pow,scatt_sq h,metric_sq h hc (clear_trace _ _ _),ht,credit]
  ring

def factor (u : ℝ) := 289/500-u/24

theorem factor_le (hu : 0 ≤ u) (hu' : u ≤ 1/4) :
    0 ≤ factor u ∧ 1/3-u/12+u^2/8 ≤ factor u^2 := by
  unfold factor
  constructor
  · linarith
  nlinarith

end Bilayer.Triplet.Cluster.Spin
