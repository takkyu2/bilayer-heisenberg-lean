module

public import Bilayer.Angular.Sharp.Cap
public import Bilayer.Quintic.Upper

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular.Sharp
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}


open Quintic Cert.Expr

variable {b : Bool} {p : Price} {q : Weights} {e : ℤ} {w : ℕ} {s r : List ℤ}

def Upper (b : Bool) (p : Price) (q : Weights) (e : ℤ) : Prop :=
  0 < (96:ℝ)*e ∧
  ∀ z : ℝ, -1 ≤ z → z < 1 → region b z → Admits (4-4*z) (p.charge z)
    (amplitude z 1 q.w) (p.rate z) (amplitude z 1 q.v) (amplitude z 1 q.b) (96*e)

def rangeU (b : Bool) : Set ℝ :=
  if b then Set.Ioc 0 1 else Set.Icc 1 (√2)

theorem in_rangeU {x : ℝ} (hx : x ∈ rangeU b) : 0 < x ∧ x^2 ≤ 2 := by
  cases b <;> norm_num [rangeU] at hx
  · exact ⟨by linarith [hx.1], (Real.le_sqrt (by linarith [hx.1]) (by norm_num)).mp hx.2⟩
  exact ⟨hx.1, by nlinarith [hx.1,hx.2]⟩

theorem test_upper (h : Formula.cover w (if b then 65537 else 92682) 65536
    (upperRule p q e) (if b then 0 else 65536) s)
    {x : ℝ} (hx : x ∈ rangeU b) :
    0 < (p.kd:ℝ)+x*horner (1-x^2) p.d ∧ 0 < eval x (criterion (left p q e)) := by
  obtain ⟨h₀,ht⟩ := in_rangeU hx
  have he := Formula.cover_valid (z:=x) (by norm_num)
    (by cases b <;> norm_num [rangeU] at hx ⊢ <;> linarith [hx.1])
    (by cases b <;> norm_num [rangeU] at hx ⊢ <;> nlinarith [hx.2]) h
  simp only [upperRule,Formula.valid,leftD,eval_sub,eval_write,eval,Int.cast_one] at he
  exact ⟨by linarith [he.1],lt_of_lt_of_le (by positivity : 0 < ((x^2)^2)^2) (sub_nonneg.mp he.2)⟩

theorem upper (he : 0 < e)
    (h : Formula.cover w (if b then 65537 else 92682) 65536
    (upperRule p q e) (if b then 0 else 65536) s)
    (hb : Formula.cover m 65537 65536 (base (left p q e) 1) 0 r) :
    Upper b p q e := by
  have ec : 0 < (96:ℝ)*e := by positivity
  refine ⟨ec,?_⟩
  intro z ha hz hr
  let x := √(1-z)
  have hx : 0 < x := Real.sqrt_pos.2 (by linarith)
  have h₂ : x^2 = 1-z := Real.sq_sqrt (by linarith)
  have xi : x ∈ rangeU b := by
    cases b <;> norm_num [rangeU,region] at hr ⊢
    · exact ⟨by nlinarith,(Real.le_sqrt hx.le (by norm_num)).mpr (by linarith)⟩
    exact ⟨hx,by nlinarith⟩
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
    refine Quintic.lift ?_ ?_ hb ?_ xi ht
    · cases b <;> first | exact isPreconnected_Ioc | exact isPreconnected_Icc
    · cases b <;> norm_num [rangeU]
    intro y hy
    obtain ⟨ha,hd⟩ := test_upper h hy
    have hy := (in_rangeU hy).1
    rw [left_eq]
    exact ⟨mul_pos (mul_pos (by norm_num) (pow_pos hy 2)) ha,mul_pos hy ec,hd⟩
  rw [left_eq,h₀] at hh
  simp only [Form.atR,hp,h₂] at hh
  apply nonneg_of_mul_nonneg_right _ hx
  unfold Price.rate Price.charge
  linear_combination hh


end Bilayer.Angular.Sharp
