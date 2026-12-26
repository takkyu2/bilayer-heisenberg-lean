module

public import Bilayer.Reach.Zero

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

/-! # Integer walks folded by the dihedral action -/

abbrev Route := List (Addr × ℤ)

def bump (x : Addr) (a : ℤ) : Route → Route
  | [] => [(x,a)]
  | (y,b) :: t => if x = y then (y,a+b) :: t else (y,b) :: bump x a t

def add (x : Addr) (a : ℤ) := bump (orient (preferred x home home) x) a

def grow : Route → Route
  | [] => []
  | (x,a) :: t =>
    add (Dynamic.join x east) (-a) <|
    add (Dynamic.join x north) (-a) <|
    add (Dynamic.join x west) (-a) <|
    add (Dynamic.join x south) (-a) (grow t)

def tally (u : Wave (box n g)) (m : ℕ) : Route → ℝ
  | [] => 0
  | (x,a)::t => a * radial (around u 3) m x + tally u m t

theorem tally_bump (x : Addr) (a : ℤ) (t : Route) :
    tally u m (bump x a t) = a * radial (around u 3) m x + tally u m t := by
  induction t with
  | nil => rfl
  | cons e t h =>
    obtain ⟨y,b⟩ := e
    rw [bump]
    split
    · subst y; rw [tally,tally]; push_cast; ring
    rw [tally,h,tally]; ring

theorem tally_add (x : Addr) (a : ℤ) (t : Route) :
    tally u m (add x a t) = a * radial (around u 3) m x + tally u m t := by
  rw [add,tally_bump,← radial_frame]
  simp only [around_orient]

theorem tally_grow (t : Route) : tally u m (grow t) = tally u (m+1) t := by
  induction t with
  | nil => rfl
  | cons e t h =>
    obtain ⟨x,a⟩ := e
    simp only [grow,tally_add,h,tally,radial,Int.cast_neg]
    ring

def NearAll (d : ℕ) (L : Route) := ∀ e ∈ L, Close d e.1

theorem near_cons {d : ℕ} {x : Addr} {a : ℤ} {t : Route} :
    NearAll d ((x,a)::t) ↔ Close d x ∧ NearAll d t := by
  simp [NearAll]

theorem near_bump {d : ℕ} {x : Addr} {t : Route} (a : ℤ)
    (hx : Close d x) (ht : NearAll d t) : NearAll d (bump x a t) := by
  induction t with
  | nil => simp [bump,NearAll,hx]
  | cons e t ih =>
    obtain ⟨y,b⟩ := e
    rw [near_cons] at ht
    rw [bump]
    split
    · exact near_cons.mpr ht
    exact near_cons.mpr ⟨ht.1,ih ht.2⟩

theorem near_add {d : ℕ} {x : Addr} {t : Route} (a : ℤ)
    (hx : Close d x) (ht : NearAll d t) : NearAll d (add x a t) :=
  near_bump _ (orient_close hx _) ht

theorem near_grow {d : ℕ} {t : Route} (ht : NearAll d t) : NearAll (d+1) (grow t) := by
  induction t with
  | nil => simp [grow,NearAll]
  | cons e t ih =>
    obtain ⟨x,a⟩ := e
    rw [near_cons] at ht
    rw [grow]
    refine near_add _ ?_ (near_add _ ?_ (near_add _ ?_ (near_add _ ?_ (ih ht.2))))
    all_goals
      have h := ht.1
      simp [Close,Pauli.Patch.Inside,Dynamic.join,east,north,west,south,abs_le] at h ⊢
      omega

end Bilayer.Reach
