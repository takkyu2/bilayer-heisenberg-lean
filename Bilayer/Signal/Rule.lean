module

public import Bilayer.Signal.Square
public import Bilayer.Cert.Form

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Converting the sign tests to integer expressions -/

open Cert Cert.Expr Cert.Formula

def cube (x : Expr) : Expr := x.sq*x

theorem eval_cube (r : ℝ) (x : Expr) : eval r (cube x) = eval r x ^ 3 := by
  rw [cube,eval_mul,eval,← pow_succ]

def rule₃ (w a v b : Expr) : Formula :=
  let i := v.sq-lit 3*b*a
  let j := lit (-2)*cube v+lit 9*b*v*a-lit 27*b.sq*w
  .both (.nn (-w)) (.either (.nn (lit 4*b*a-v.sq)) (.both (.nn v)
    (.both (.nn j) (.nn (j.sq-lit 4*cube i)))))

def rule₄ (c w a v b : Expr) : Formula :=
  let q := lit 4*b*c
  let h := lit 2*q+v*w
  let i := a.sq+lit 3*(q-v*w)
  let j := lit (-2)*cube a+lit 9*a*(v*w-q)+lit 27*(a*q-b*w.sq-c*v.sq)
  let f := lit 8*b*a-lit 3*v.sq
  .both (.nn a) (.both (.nn i)
    (.both (.either (.nn j) (.nn (lit 4*cube i-j.sq)))
    (.both (.either (.nn f) (.nn (lit 16*b.sq*i-f.sq)))
    (.either (.nn (lit 4*a.sq*q-h.sq)) (.both (.nn h) (.nn (lit 9*q-a.sq)))))))

def rule (c w a v b : Expr) := either (rule₃ w a v b) (rule₄ c w a v b)

theorem rule_ok (r : ℝ) (c w a v b : Expr) :
    valid r (rule c w a v b) ↔ safe (eval r c) (eval r w) (eval r a) (eval r v) (eval r b) := by
  simp only [rule,rule₃,rule₄,valid,eval_sub,eval_cube,eval,
    safe,cubic,quartic,neg_nonneg]
  norm_num

end Bilayer.Signal
