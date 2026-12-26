module

public import Bilayer.Quintic.Contact
public import Bilayer.Quintic.Eliminate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert


/-! # Integer certificates for an entire interval of coefficients -/

open Cert.Expr

def Form.atX (f : Form Expr) (x : ℝ) : Form ℝ :=
  ⟨eval x f.k,eval x f.l,eval x f.m,eval x f.n,eval x f.p,eval x f.q⟩

def criterion (f : Form Expr) :=
  eliminate f.l (lit 2*f.m) (lit 3*f.n) (lit 4*f.p) (lit 5*f.q)
    (lit 5*f.k) (lit 4*f.l) (lit 3*f.m) (lit 2*f.n) f.p

theorem criterion_eq (f : Form Expr) (x : ℝ) :
    eval x (criterion f) = (f.atX x).test := by
  simp only [criterion,eliminate,det,eval_sub,eval,Form.test,Form.atX]
  norm_num

def intAt (z : ℤ) : Expr → ℤ
  | lit a => a
  | var => z
  | add a b => intAt z a + intAt z b
  | mul a b => intAt z a * intAt z b
  | neg a => -intAt z a
  | Expr.sq a => (intAt z a)^2

theorem intAt_eq (z : ℤ) (p : Expr) : (intAt z p : ℝ) = eval z p := by
  induction p <;> simp_all only [intAt,eval,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_pow]

def start (f : Form Expr) (z : ℤ) : Expr :=
  let i := lit 1 - var
  lit (intAt z f.k)*i.sq.sq*i + lit (intAt z f.l)*var*i.sq.sq +
  lit (intAt z f.m)*var.sq*i.sq*i + lit (intAt z f.n)*var.sq*var*i.sq +
  lit (intAt z f.p)*var.sq.sq*i + lit (intAt z f.q)*var.sq.sq*var

theorem start_eq (f : Form Expr) (z : ℤ) (x : ℝ) :
    eval x (start f z) = (f.atX z).atI x := by
  simp only [start,eval_sub,eval,intAt_eq,Int.cast_one,Form.atI,Form.atX]
  ring

theorem continuous_eval (p : Expr) : Continuous fun x => eval x p := by
  induction p <;> simp only [eval] <;> fun_prop

theorem continuous_atI (f : Form Expr) :
    Continuous (fun p : ℝ × ℝ => (f.atX p.1).atI p.2) := by
  have hc (e : Expr) : Continuous fun p : ℝ × ℝ => eval p.1 e :=
    (continuous_eval e).comp continuous_fst
  simp only [Form.atX,Form.atI]
  fun_prop

def base (f : Form Expr) (y : ℤ) := Formula.nn (start f y - lit 1)

theorem at_base {f : Form Expr} {y : ℤ} {w : ℕ} {s : List ℤ}
    (h : Formula.cover w 65537 65536 (base f y) 0 s)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) : 0 < (f.atX y).atI x := by
  have he := Formula.cover_valid (z:=x) (by norm_num) (by norm_num; linarith [hx.1])
    (by norm_num; linarith [hx.2]) h
  simp only [base,Formula.valid,eval_sub,start_eq,eval,Int.cast_one] at he
  linarith

theorem lift {f : Form Expr} {y : ℤ} {w : ℕ} {s : List ℤ} {S : Set ℝ}
    (hs : IsPreconnected S) (hy : (y:ℝ) ∈ S)
    (h : Formula.cover w 65537 65536 (base f y) 0 s)
    (hp : ∀ z ∈ S, 0 < (f.atX z).k ∧ 0 < (f.atX z).q ∧ 0 < eval z (criterion f))
    {z t : ℝ} (hz : z ∈ S) (ht : 0 ≤ t) : 0 ≤ (f.atX z).atR t := by
  refine contact hs f.atX (continuous_atI f) (fun r hr =>
    ⟨(hp r hr).1,(hp r hr).2.1⟩) ?_ hy (at_base h) hz ht
  intro r hr x h₁ h₂
  have hd := (hp r hr).2.2
  rw [criterion_eq,Form.test_zero h₁ h₂] at hd
  exact lt_irrefl _ hd

end Bilayer.Quintic
