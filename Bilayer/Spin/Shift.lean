module

public import Bilayer.Spin.Active

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # A diagonal shift shared by the interpolation and the spectral estimate -/

def shift : ℝ := 100000
def raised (u : ℝ) : ℝ := u + 8*shift/3
def penalty (u : ℝ) : ℝ := 1/8 + u/16
def rootTerm (u : ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0 else lambda d/4 - penalty u * (d+2) + d/200000

theorem raised_eq (u : ℝ) : credit (raised u) = credit u + shift := by
  unfold credit raised
  ring

theorem raised_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ raised u := by
  unfold raised shift
  positivity

theorem shift_sq (x y : Poly R) (s : ℝ) :
    amp (x - (s:ℂ) • y)^2 =
      amp x^2 - 2*s*(form x y).re + s^2*amp y^2 := by
  rw [amp_sq_eq,amp_sq_eq,amp_sq_eq,form_sub_left,form_sub_right,form_sub_right,
    form_smul_left,form_smul_left,form_smul_right,form_smul_right,form_comm y x]
  simp only [Complex.conj_ofReal,Complex.sub_re,Complex.re_ofReal_mul,Complex.conj_re]
  ring

theorem shift_amp (x y : Poly R) {d : ℝ} (hd : 0 < d) (hx : amp x ≤ d * amp y) :
    amp (x - (↑(d*shift):ℂ) • y) * amp y ≤
      (d*shift+d/200000)*amp y^2 - (form x y).re := by
  have h := sq_nonneg (amp (x - (↑(d*shift):ℂ) • y) - d*shift*amp y)
  rw [sub_sq,shift_sq] at h
  apply le_of_mul_le_mul_left _ hd
  have ht := pow_le_pow_left₀ (amp_nonneg _) hx 2
  unfold shift at *
  linarith only [h,ht]

theorem active_form_sum {u : ℝ} (hi : i ∉ D) (hd : D.card ≤ 4) (hx : Lies M x)
    (hi' : i ∈ M) (hs : D ⊆ M) :
    -(form (∑ j ∈ D, active u i j x) x).re ≤
    lambda D.card/4*amp x^2 - penalty u * ∑ j ∈ D, amp (tracePair i j x)^2 := by
  have h := spin_one_star hi hd hx hi' hs
  rw [form_sum_left,Complex.re_sum] at h
  rw [form_sum_left,Complex.re_sum]
  simp only [active_form,sum_add_distrib,← mul_sum,penalty]
  linarith only [h]

theorem active_sum {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hi : i ∉ D) (hx : Lies M x) (hi' : i ∈ M) (hs : D ⊆ M) :
    amp (∑ j ∈ D, active u i j x) ≤ (D.card:ℝ)*amp x := by
  have hf (j : R) (hj : j ∈ D) := lies_active hx hi' (hs hj) u
  rw [← (Lies.sum _ _ hf).total]
  refine (total_sum _ _).trans ?_
  simpa using sum_le_sum (s:=D) (f:=fun j => total (active u i j x))
    (g:=fun _ => amp x) (fun j hj => by
      rw [(hf j hj).total]
      exact active_le (by rintro rfl; contradiction) hu hu' x)

end Bilayer.Triplet.Cluster.Spin
