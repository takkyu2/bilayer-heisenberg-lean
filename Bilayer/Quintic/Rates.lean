module

public import Bilayer.Quintic.Energy
public import Bilayer.Quintic.Formula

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


/-! # Two layer characters and their polynomial prices -/

open Cert.Expr

def Upper (p : Price) (q : Weights) (e : ℤ) : Prop :=
  0 < (96:ℝ)*e ∧
  ∀ z : ℝ, -1 ≤ z → z < 1 → Admits (4-4*z) (p.charge z)
    (amplitude z 1 q.w) (p.rate z) (amplitude z 1 q.v) (amplitude z 1 q.b) (96*e)

def Lower (p : Price) (q : Weights) (e : ℤ) : Prop :=
  ∀ z : ℝ, -1 ≤ z → z ≤ 1 → Admits (4-4*z+2*p.ratio) (p.charge' z)
    (amplitude z (-1) q.w) (p.rate' z) (amplitude z (-1) q.v) (amplitude z (-1) q.b) (96*e)

def leftD (p : Price) := lit p.kd + var*write (lit 1-var.sq) p.d

def left (p : Price) (q : Weights) (e : ℤ) : Form Expr :=
  let z := lit 1-var.sq
  ⟨lit 8*var.sq*leftD p,-(var*atSign z 1 q.w),lit p.ka+var*write z p.a,
    -(var*atSign z 1 q.v),var*atSign z 1 q.b,var*lit (96*e)⟩

def right (p : Price) (q : Weights) (e : ℤ) : Form Expr :=
  ⟨(lit 8000*(lit 1-var)+lit (4*p.ref))*write var p.altD,
    -atSign var (-1) q.w,write var p.altA,-atSign var (-1) q.v,
    atSign var (-1) q.b,lit (96*e)⟩

def upperRule (p : Price) (q : Weights) (e : ℤ) :=
  Formula.both (.nn (leftD p-lit 1)) (.nn (criterion (left p q e)-var.sq.sq.sq))

def lowerRule (p : Price) (q : Weights) (e : ℤ) :=
  Formula.both (.nn (write var p.altD-lit 1)) (.nn (criterion (right p q e)-lit 1))

theorem left_eq (p : Price) (q : Weights) (e : ℤ) (x : ℝ) :
    (left p q e).atX x =
      ⟨8*x^2*(p.kd+x*horner (1-x^2) p.d),-(x*amplitude (1-x^2) 1 q.w),
        p.ka+x*horner (1-x^2) p.a,-(x*amplitude (1-x^2) 1 q.v),
        x*amplitude (1-x^2) 1 q.b,x*(96*e)⟩ := by
  simp only [left,leftD,Form.atX,eval_neg,eval_atSign,eval_write,eval_sub,eval]
  push_cast
  rfl

theorem right_eq (p : Price) (q : Weights) (e : ℤ) (z : ℝ) :
    (right p q e).atX z =
      ⟨2*(4-4*z+2*p.ratio)*p.charge' z,-amplitude z (-1) q.w,
        p.rate' z,-amplitude z (-1) q.v,amplitude z (-1) q.b,96*e⟩ := by
  simp only [right,Form.atX,eval_neg,eval_atSign,eval_write,eval_sub,eval,
    Price.ratio,Price.charge',Price.rate']
  push_cast
  congr 1
  ring

end Bilayer.Quintic
