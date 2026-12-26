module

public import Bilayer.Cert.Expr

@[expose] public section
noncomputable section

namespace Bilayer.Cert
open Finset


/-! # Scalar certificates for the two staggered branches

Integer data have the common scale unit. Polynomials are listed
constant coefficient first. -/

def unit : ℤ := 100000000

def val (i : ℤ) := (i:ℝ) / (unit:ℝ)

def horner (x : ℝ) : List ℤ → ℝ
  | [] => 0
  | k::s => (k:ℝ) + x * horner x s

def poly (s : List ℤ) (x : ℝ) := horner x s / (unit:ℝ)

structure Row where
  lo : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  h : ℤ
  r : ℤ
  k : ℤ
  plus : List ℤ
  minus : List ℤ
  av : ℤ
  mix : ℤ
  rung : ℤ
  shift : ℤ

open Expr

def write (x : Expr) : List ℤ → Expr
  | [] => lit 0
  | k::s => lit k + x * write x s

theorem eval_write (x : ℝ) (e : Expr) (s : List ℤ) :
    eval x (write e s) = horner (eval x e) s := by
  induction s with
  | nil => simp [write,eval,horner]
  | cons k s ih => rw [write,eval_add,eval_mul,ih,eval,horner]

namespace Row

def cross (q : Row) := q.av - q.mix - 2*unit

def plusF (q : Row) : Formula :=
  let t := var
  let z := lit 1 - t.sq
  let m := lit q.k + t * write z q.plus
  let f := lit unit * (lit 4 * z + lit 1).sq + lit (4*(q.b+q.cross)) * z + lit (q.c+q.d)
  let a := lit (2*q.h) * (lit 1 + z) + lit q.r
  .both (.nn m) (.either (.nn (-f)) (.nn (lit 16 * a * m.sq - lit unit * f.sq)))

def minusF (q : Row) : Formula :=
  let z := var
  let m := write z q.minus
  let f := lit unit * (lit 4 * z - lit 1).sq + lit (4*(q.b-q.cross)) * z + lit (q.d-q.c)
  let a := lit (2*unit) * (lit 1 - z) + lit q.lo
  .both (.nn m) (.either (.nn (-f)) (.nn
    (lit (4*q.h) * a * m.sq - lit (unit*unit) * (lit 1 + z) * f.sq)))

end Row
end Bilayer.Cert
