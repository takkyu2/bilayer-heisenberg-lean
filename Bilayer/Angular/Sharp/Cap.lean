module

public import Bilayer.Angular.Endpoint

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

/-! Use the separate upper bounds (1 ± z)² for the cosine difference.
Both inequalities hold everywhere. Each frequency test only needs the
half on which the corresponding bound is the smaller one. -/

def direction (b : Bool) : ℤ := if b then -1 else 1
def limitY (b : Bool) (z : ℝ) := (1 + (direction b:ℝ)*z)^2

def region (b : Bool) (z : ℝ) : Prop := if b then 0 ≤ z else z ≤ 0

theorem enters (z : ℝ) : ∃ b, region b z := by
  rcases le_total 0 z with h|h
  · exact ⟨true,h⟩
  exact ⟨false,h⟩

theorem weight_le (k : Rung n) (b : Bool) (z : ℝ) (hz : z = gamma k ∨ z = -gamma k) :
    weight k ≤ limitY b z := by
  have hc (i : Coord n) : -1 ≤ cosC i ∧ cosC i ≤ 1 :=
    abs_le.mp ((Complex.abs_re_le_norm _).trans_eq (unitC_norm _))
  have h := hc k.1
  have ht := hc k.2
  have hp := mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr ht.2)
  have hm := mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr ht.1)
  rcases hz with rfl|rfl <;> cases b <;>
    norm_num [limitY,direction,weight,gamma] <;> nlinarith

theorem between (k : Rung n) {b : Bool} {z : ℝ} (hz : z = gamma k ∨ z = -gamma k)
    {a t x y : ℝ} (h : a ≤ x) (h' : a + limitY b z * t ≤ x + limitY b z * y) :
    a + weight k*t ≤ x + weight k*y := by
  rcases le_total t y with he|he
  · exact add_le_add h (mul_le_mul_of_nonneg_left he (weight_bounds k).1)
  linarith only [h',mul_le_mul_of_nonneg_right (weight_le k b z hz) (sub_nonneg.mpr he)]

def modify (b : Bool) (f d : List ℤ) :=
  plusList f (plusList d (plusList (0::d.map (fun a => 2*direction b*a)) (0::0::d)))

theorem eval_modify (b : Bool) (x : ℝ) (f d : List ℤ) :
    horner x (modify b f d) = horner x f + limitY b x*horner x d := by
  have h : horner x (d.map fun a => 2*direction b*a) = 2*direction b*horner x d := by
    induction d <;> simp_all [horner]
    ring
  rw [modify,eval_plus,eval_plus,eval_plus,horner,horner,horner,h]
  cases b <;> norm_num [limitY,direction] <;> ring

def scaleBand (t : ℤ) (d : Band) : Band :=
  d.map fun a => (t*a.1,t*a.2)

theorem scaleBand_eval (x s : ℝ) (t : ℤ) (d : Band) :
    amplitude x s (scaleBand t d) = t * amplitude x s d := by
  unfold scaleBand
  induction d <;> simp_all [amplitude]
  ring

def tilt (b : Bool) (f d : Band) :=
  plusList f (plusList (scaleBand 16 d)
    (plusList ((0,0)::scaleBand (8*direction b) d) ((0,0)::(0,0)::d)))

theorem amplitude_tilt (b : Bool) (x s : ℝ) (f d : Band) :
    amplitude x s (tilt b f d) = amplitude x s f + 16*limitY b x*amplitude x s d := by
  rw [tilt,amplitude_plus,amplitude_plus,amplitude_plus,amplitude,amplitude,amplitude,
    scaleBand_eval,scaleBand_eval]
  cases b <;> norm_num [limitY,direction] <;> ring

def endpoint (b : Bool) (p : Price) (d : Shift) : Price :=
  ⟨modify b p.a d.a,modify b p.d d.d,p.ka,p.kd,modify b p.altA d.altA,
    modify b p.altD d.altD,p.ref⟩

def lifted (b : Bool) (q r : Weights) : Weights :=
  ⟨tilt b q.w r.w,tilt b q.v r.v,tilt b q.b r.b⟩

theorem density_lift (b : Bool) (q r : Weights) (e : ℤ) (u : Wave (box n g)) (k : Mode n) :
    Quintic.density (lifted b q r) e u k =
      Quintic.density q e u k + limitY b (zeta k)*(16*Signal.value r u k) := by
  simp only [Quintic.density,lifted,amplitude_tilt,Signal.value]
  ring

end Bilayer.Angular.Sharp
