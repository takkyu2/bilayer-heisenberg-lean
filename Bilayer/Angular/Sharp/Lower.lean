module

public import Bilayer.Angular.Sharp.Upper
public import Bilayer.Quintic.Lower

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

def Lower (b : Bool) (p : Price) (q : Weights) (e : ℤ) : Prop :=
  ∀ z : ℝ, -1 ≤ z → z ≤ 1 → region b z → Admits (4-4*z+2*p.ratio) (p.charge' z)
    (amplitude z (-1) q.w) (p.rate' z) (amplitude z (-1) q.v) (amplitude z (-1) q.b) (96*e)

def rangeL (b : Bool) : Set ℝ :=
  Set.Icc (if b then 0 else -1) (if b then 1 else 0)

theorem test_lower (h : Formula.cover w (if b then 65537 else 1) 65536
    (lowerRule p q e) (if b then 0 else -65536) s)
    {z : ℝ} (hz : z ∈ rangeL b) :
    0 < p.charge' z ∧ 0 < eval z (criterion (right p q e)) := by
  have he := Formula.cover_valid (z:=z) (by norm_num) (by cases b <;> norm_num [rangeL] at hz ⊢ <;> linarith [hz.1])
    (by cases b <;> norm_num [rangeL] at hz ⊢ <;> linarith [hz.2]) h
  simp only [lowerRule,Formula.valid,eval_sub,eval_write,eval,Int.cast_one] at he
  unfold Price.charge'
  constructor <;> linarith [he.1,he.2]

theorem lower (he : 0 < e)
    (h : Formula.cover w (if b then 65537 else 1) 65536
    (lowerRule p q e) (if b then 0 else -65536) s)
    (hb : Formula.cover m 65537 65536 (base (right p q e) 0) 0 r)
    (hr : 0 < p.ratio) : Lower b p q e := by
  intro z ha hz hr
  have zi : z ∈ rangeL b := by
    cases b
    · exact ⟨ha,hr⟩
    exact ⟨hr,hz⟩
  refine ⟨by linarith,(test_lower h zi).1,?_⟩
  intro t ht
  have hh : 0 ≤ ((right p q e).atX z).atR t := by
    refine Quintic.lift isPreconnected_Icc ?_ hb ?_ zi ht
    · cases b <;> norm_num [rangeL]
    intro y hy
    obtain ⟨hc,hd⟩ := test_lower h hy
    have h1 : y ≤ 1 := by cases b <;> norm_num [rangeL] at hy <;> linarith [hy.2]
    rw [right_eq]
    exact ⟨mul_pos (by linarith) hc,by dsimp; positivity,hd⟩
  rw [right_eq] at hh
  exact hh


end Bilayer.Angular.Sharp
