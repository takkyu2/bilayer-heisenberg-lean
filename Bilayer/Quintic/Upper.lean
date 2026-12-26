module

public import Bilayer.Quintic.Rates

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}

open Cert.Expr

variable {p : Price} {q : Weights} {e : ℤ} {m w : ℕ} {s r : List ℤ}


/-! # The branch with the singularity at zero momentum -/

theorem test_upper (h : Formula.cover w 92682 65536 (upperRule p q e) 0 s)
    {x : ℝ} (hx : x ∈ Set.Ioc (0:ℝ) (√2)) :
    0 < (p.kd:ℝ)+x*horner (1-x^2) p.d ∧ 0 < eval x (criterion (left p q e)) := by
  have ht : x^2 ≤ 2 := (Real.le_sqrt hx.1.le (by norm_num)).mp hx.2
  have he := Formula.cover_valid (z:=x) (by norm_num) (by norm_num; linarith [hx.1])
    (by norm_num; nlinarith) h
  simp only [upperRule,Formula.valid,leftD,eval_sub,eval_write,eval,Int.cast_one] at he
  have h₀ := hx.1
  exact ⟨by linarith [he.1],lt_of_lt_of_le (by positivity : 0 < ((x^2)^2)^2) (sub_nonneg.mp he.2)⟩

theorem upper (he : 0 < e)
    (h : Formula.cover w 92682 65536 (upperRule p q e) 0 s)
    (hb : Formula.cover m 65537 65536 (base (left p q e) 1) 0 r) :
    Upper p q e := by
  have ec : 0 < (96:ℝ)*e := by positivity
  refine ⟨ec,?_⟩
  intro z ha hz
  let x := √(1-z)
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have h₂ : x^2 = 1-z := Real.sq_sqrt (by linarith)
  have xi : x ∈ Set.Ioc (0:ℝ) (√2) :=
    ⟨hx,(Real.le_sqrt hx.le (by norm_num)).mpr (by linarith)⟩
  have hp (a : ℤ) (f : List ℤ) :
      (a:ℝ)+x*horner z f = x*(horner z f+a*pole z) := by
    change _ = x*(horner z f+a*x⁻¹)
    field_simp
    ring
  have h₀ : 1-x^2 = z := by linarith
  have hd := (test_upper h xi).1
  rw [h₀,hp] at hd
  refine ⟨by linarith,pos_of_mul_pos_right hd hx.le,?_⟩
  intro t ht
  have hh : ((left p q e).atX x).atR t ≥ 0 := by
    refine Quintic.lift isPreconnected_Ioc ?_ hb ?_ xi ht
    · norm_num
    intro y hy
    obtain ⟨ha,hd⟩ := test_upper h hy
    rw [left_eq]
    exact ⟨mul_pos (mul_pos (by norm_num) (pow_pos hy.1 2)) ha,mul_pos hy.1 ec,hd⟩
  rw [left_eq,h₀] at hh
  simp only [Form.atR,hp,h₂] at hh
  apply nonneg_of_mul_nonneg_right _ hx
  unfold Price.rate Price.charge
  linear_combination hh

end Bilayer.Quintic
