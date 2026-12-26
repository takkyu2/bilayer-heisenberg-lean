module

public import Bilayer.Signal.Rule
public import Bilayer.Order.Radius

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Weights for the zeroth, second and third spectral moments -/

open Cert Cert.Expr

abbrev Band := List (ℤ × ℤ)

def amplitude (z s : ℝ) : Band → ℝ
  | [] => 0
  | k::t => 96 * (k.1 + s * k.2) + (4*z)*amplitude z s t

def atSign (z : Expr) (s : ℤ) (p : Band) :=
  write (lit 4*z) (p.map fun k => 96*(k.1+s*k.2))

def massAt (p : Band) : ℤ := p.foldr (fun k x => 96*(k.1+k.2) + 4*x) 0

theorem eval_atSign (x : ℝ) (z : Expr) (s : ℤ) (p : Band) :
    eval x (atSign z s p) = amplitude (eval x z) s p := by
  induction p with
  | nil => simp [atSign,eval_write,horner,amplitude]
  | cons a p ih =>
    unfold atSign at *
    rw [List.map_cons,write,eval_add,eval_mul,ih,amplitude,eval_mul,eval,eval]
    push_cast
    rfl

theorem mass_at (p : Band) : amplitude 1 1 p = massAt p := by
  induction p with
  | nil => simp [massAt,amplitude]
  | cons a p ih =>
    rw [amplitude,ih]
    simp [massAt]

structure Weights where
  w : Band
  v : Band
  b : Band

structure Price where
  a : List ℤ
  d : List ℤ
  ka : ℤ
  kd : ℤ
  altA : List ℤ
  altD : List ℤ
  ref : ℤ

namespace Price
variable (p : Price)

def rate (z : ℝ) := horner z p.a + p.ka * pole z
def charge (z : ℝ) := horner z p.d + p.kd * pole z
def rate' (z : ℝ) := horner z p.altA
def charge' (z : ℝ) := 1000 * horner z p.altD
def ratio := (p.ref:ℝ) / 1000

def plus (q : Weights) : Formula :=
  let t := var
  let z := lit 1 - t.sq
  let A := lit p.ka + t*write z p.a
  let D := lit p.kd + t*write z p.d
  let b := atSign z 1 q.b
  .both (.nn (b-lit 1)) (.both (.nn (D-lit 1))
    (rule (lit 8*t.sq*D) (t*atSign z 1 q.w) A (t*atSign z 1 q.v) (t*b)))

def minus (q : Weights) : Formula :=
  let z := var
  let A := write z p.altA
  let D := write z p.altD
  let b := atSign z (-1) q.b
  .both (.nn (b-lit 1)) (.both (.nn (D-lit 1))
    (rule ((lit 8000*(lit 1-z)+lit (4*p.ref))*D)
      (atSign z (-1) q.w) A (atSign z (-1) q.v) b))

end Price
end Bilayer.Signal
