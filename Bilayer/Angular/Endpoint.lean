module

public import Bilayer.Quintic.Totals
public import Bilayer.Angular.Moment

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

/-! # The two angular endpoints with identical pole coefficients -/

def plusList {α : Type} [Add α] : List α → List α → List α
  | [], g => g
  | a::p, [] => a::p
  | a::p, b::q => (a+b) :: plusList p q

def modify (f d : List ℤ) :=
  plusList f (plusList d (0::0::d.map Neg.neg))

theorem eval_plus (x : ℝ) (f d : List ℤ) :
    horner x (plusList f d) = horner x f + horner x d := by
  induction f generalizing d with
  | nil => simp [horner,plusList]
  | cons a f ih =>
    cases d <;> simp [horner,plusList,ih]
    ring

theorem eval_modify (x : ℝ) (f d : List ℤ) :
    horner x (modify f d) = horner x f + (1-x^2)*horner x d := by
  have h : horner x (d.map Neg.neg) = -horner x d := by
    induction d <;> simp_all [horner]
    ring
  rw [modify,eval_plus,eval_plus,horner,horner,h]
  ring

def tilt (f d : Band) :=
  plusList f (plusList (d.map fun a => (16*a.1,16*a.2))
    ((0,0)::(0,0)::d.map fun a => (-a.1,-a.2)))

theorem amplitude_plus (x s : ℝ) (f d : Band) :
    amplitude x s (plusList f d) = amplitude x s f + amplitude x s d := by
  induction f generalizing d with
  | nil => simp [amplitude,plusList]
  | cons a f ih =>
    cases d <;> simp [amplitude,plusList,ih]
    ring

theorem amplitude_tilt (x s : ℝ) (f d : Band) :
    amplitude x s (tilt f d) = amplitude x s f + 16*(1-x^2)*amplitude x s d := by
  have ha : amplitude x s (d.map fun a => (16*a.1,16*a.2)) = 16 * amplitude x s d := by
    induction d <;> simp_all [amplitude]
    ring
  have hb : amplitude x s (d.map fun a => (-a.1,-a.2)) = -amplitude x s d := by
    clear ha
    induction d <;> simp_all [amplitude]
    ring
  rw [tilt,amplitude_plus,amplitude_plus,amplitude,amplitude,ha,hb]
  ring

structure Shift where
  a : List ℤ
  d : List ℤ
  altA : List ℤ
  altD : List ℤ

def endpoint (p : Price) (d : Shift) : Price :=
  ⟨modify p.a d.a,modify p.d d.d,p.ka,p.kd,modify p.altA d.altA,
    modify p.altD d.altD,p.ref⟩

def lifted (q r : Weights) : Weights :=
  ⟨tilt q.w r.w,tilt q.v r.v,tilt q.b r.b⟩

theorem density_lift (q r : Weights) (e : ℤ) (u : Wave (box n g)) (k : Mode n) :
    Quintic.density (lifted q r) e u k =
      Quintic.density q e u k + (1-(gamma k.1)^2)*(16*Signal.value r u k) := by
  have hz : (zeta k)^2 = (gamma k.1)^2 := by
    rcases k with ⟨k,_|_⟩ <;> simp [zeta,parityM,sublatticeSign]
  simp only [Quintic.density,lifted,amplitude_tilt,Signal.value,hz]
  ring

end Bilayer.Angular
