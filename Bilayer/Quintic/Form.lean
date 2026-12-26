module

public import Bilayer.Signal.Split

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert


/-! # Homogenizing a polynomial of degree five on a half-line -/

structure Form (R : Type) where
  k : R
  l : R
  m : R
  n : R
  p : R
  q : R

namespace Form

variable (f : Form ℝ)

def atR (t : ℝ) :=
  f.k+t*(f.l+t*(f.m+t*(f.n+t*(f.p+t*f.q))))

def atI (x : ℝ) :=
  f.k*(1-x)^5+f.l*x*(1-x)^4+f.m*x^2*(1-x)^3+
  f.n*x^3*(1-x)^2+f.p*x^4*(1-x)+f.q*x^5

def slope (t : ℝ) :=
  f.l+t*(2*f.m+t*(3*f.n+t*(4*f.p+t*5*f.q)))

theorem atI_of_lt {x : ℝ} (h : x < 1) :
    f.atI x = (1-x)^5 * f.atR (x/(1-x)) := by
  have he : 0 < 1-x := by linarith
  unfold atI atR
  field_simp
  ring

theorem atR_of_nn {t : ℝ} (h : 0 ≤ t) :
    f.atR t = (1+t)^5 * f.atI (t/(1+t)) := by
  have he : 0 < 1+t := by linarith
  unfold atI atR
  field_simp
  ring

theorem transfer {t : ℝ} (h : 0 ≤ t) (hs : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f.atI x) :
    0 ≤ f.atR t := by
  have he : 0 < 1+t := by linarith
  rw [f.atR_of_nn h]
  exact mul_nonneg (by positivity)
    (hs _ ⟨div_nonneg h he.le,(div_le_iff₀ he).mpr (by linarith)⟩)

theorem derivative (t : ℝ) : HasDerivAt f.atR (f.slope t) t := by
  have h := hasDerivAt_id' t
  have k (a : ℝ) := hasDerivAt_const t a
  have d := (k f.k).add (h.fun_mul ((k f.l).add (h.fun_mul ((k f.m).add
    (h.fun_mul ((k f.n).add (h.fun_mul ((k f.p).add (h.fun_mul (k f.q))))))))))
  convert d using 1
  · rfl
  simp only [slope,Pi.add_apply]
  ring

theorem internal (hk : 0 < f.k) (hq : 0 < f.q)
    (hs : ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ f.atI x)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hz : f.atI x = 0) :
    ∃ t, f.atR t = 0 ∧ f.slope t = 0 := by
  have hp : 0 < x := hx.1.lt_of_ne fun e => by
    subst x
    simp [atI,hk.ne'] at hz
  have he : x < 1 := hx.2.lt_of_ne fun e => by
    subst x
    simp [atI,hq.ne'] at hz
  have ht := sub_pos.mpr he
  have hi := div_pos hp ht
  rw [f.atI_of_lt he] at hz
  have hh := (mul_eq_zero.mp hz).resolve_left (pow_pos ht 5).ne'
  have hm : IsMinOn f.atR (Set.Ici 0) (x/(1-x)) :=
    fun _ h => hh.le.trans (f.transfer h hs)
  exact ⟨_,hh,(hm.isLocalMin (Ici_mem_nhds hi)).hasDerivAt_eq_zero (f.derivative _)⟩

end Form

end Bilayer.Quintic
