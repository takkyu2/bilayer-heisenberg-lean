module

public import Bilayer.Reach.Walk

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! # Evaluate the displacement rows after the final walk step -/

def cut (x : Addr) : Lin :=
  if |x.1.1| ≤ 3 ∧ |x.1.2| ≤ 3 then
    Lin.lookup (3,orient (preferred x home home) x)
  else []

def render : Route → Lin
  | [] => []
  | (x,a)::t => Lin.mul a (cut x) ++ render t

def advance : ℕ → Route → Lin
  | 0, t => Lin.compact (render t)
  | m+1, t => advance m (grow t)

variable (hn : 26 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn hg hu

theorem cut_val {x : Addr} (hc : Close 12 x) :
    Lin.val u (cut x) = 96 * around u 3 x := by
  rw [cut]
  split
  next h =>
    rw [Lin.lookup_eq]
    have h₄ : Close 4 x := by simp only [Close,Pauli.Patch.Inside]; omega
    exact Lin.localLin_val (show 12 < side n by omega) hg hu
      (show 3=0 ∨ 3=2 ∨ 3=3 by decide) h₄
  next h =>
    rw [third_zero hn hg hu hc (by simpa [Close,Pauli.Patch.Inside] using h),mul_zero,Lin.val_nil]

theorem render_val {t : Route} (ht : NearAll 12 t) :
    Lin.val u (render t) = 96 * tally u 0 t := by
  induction t with
  | nil => simp [render,tally]
  | cons e t ih =>
    obtain ⟨x,a⟩ := e
    rw [near_cons] at ht
    rw [render,Lin.val_append,Lin.val_mul,cut_val hn hg hu ht.1,ih ht.2,tally,radial]
    ring

theorem advance_val {t : Route} {d : ℕ} (h : d+m ≤ 12) (ht : NearAll d t) :
    Lin.val u (advance m t) = 96 * tally u m t := by
  induction m generalizing t d with
  | zero =>
    rw [advance,Lin.val_compact,render_val hn hg hu]
    intro e he
    have a := ht e he
    simp only [Close,Pauli.Patch.Inside] at a ⊢
    omega
  | succ m ih =>
    rw [advance,ih (by omega : d+1+m ≤ 12) (near_grow ht),tally_grow]

def base (b : Bool) : Addr := if b then vertical else home
def initial (b : Bool) (x : Addr) : Route := [(x,if b then -1 else 1)]
def wide (m : ℕ) (b : Bool) := advance m (initial b (base b))

theorem wide_val (hm : m ≤ 12) (b : Bool) :
    Lin.val u (wide m b) = 96 * 𝔼 p, symbol m b p * spectrum u p 3 := by
  have h : NearAll 0 (initial b (base b)) := by
    cases b <;> simp [NearAll,initial,base,Close,Pauli.Patch.Inside,vertical,home]
  rw [wide,advance_val hn hg hu (by omega : 0 + m ≤ 12) h,measured]
  cases b <;> simp [initial,tally,base,filtered]

end Bilayer.Reach
