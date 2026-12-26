module

public import Bilayer.Range.Outside

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

open Pauli.Patch (Inside q_inj)

variable {a : Atlas} {c : Chart P} {r : Cells P} {b : Bool} {l t L : List Pin}
  {M : List Cell} {z : ℕ → ℕ} {y m : ℕ}

/-! # Encoding all incidences of the extended trial -/

structure Port where
  pin : Option Pin
  rays : List (Pin × ℕ)
  deriving DecidableEq

abbrev Sheet := List Port

def Port.Valid (o : Port) (a : Atlas) (b : Bool) (L : List Pin) (v : Cell) : Prop :=
  (∀ i, o.pin = some i ↔ a i = (v,!b)) ∧
    o.rays = L.map fun i => (i,label (v-(a i).1))

instance (o : Port) (a : Atlas) (b : Bool) (L : List Pin) (v : Cell) :
    Decidable (o.Valid a b L v) := by unfold Port.Valid; infer_instance

def Aligned (a : Atlas) (b : Bool) (L : List Pin) : List Cell → Sheet → Prop
  | [],[] => True
  | v::M,o::S => o.Valid a b L v ∧ Aligned a b L M S
  | _,_ => False

instance (a : Atlas) (b : Bool) (L : List Pin) (M : List Cell) (S : Sheet) :
    Decidable (Aligned a b L M S) := by
  induction M generalizing S with
  | nil =>
    cases S
    · exact isTrue trivial
    · exact isFalse id
  | cons v M ih =>
    cases S with
    | nil => exact isFalse id
    | cons o S =>
      change Decidable (o.Valid a b L v ∧ Aligned a b L M S)
      exact instDecidableAnd

def Value (a : Atlas) (b : Bool) (L : List Pin) (S : Sheet) (M : List Cell) :=
  Footprint a b L M ∧ Aligned a b L M S

instance (a : Atlas) (b : Bool) (L : List Pin) (S : Sheet) (M : List Cell) :
    Decidable (Value a b L S M) := by unfold Value; infer_instance

def tagged (p : Option Pin) (y : ℕ) : Bool :=
  match p with
  | none => false
  | some i => y.testBit i.val

def present (p : Option Pin) (l : List Pin) : Bool :=
  match p with
  | none => false
  | some i => decide (i ∈ l)

theorem tagged_ok (c : Chart P) (p : Option Pin) (j : Site P)
    (hp : ∀ i, p = some i ↔ c i = j) (y : ℕ) : assign c y j = tagged p y := by
  cases p with
  | none =>
    have he : ¬∃ i, c i = j := by simp [← hp]
    rw [assign,dite_eq_right he]; rfl
  | some i => rw [← (hp i).mp rfl,assign_at]; rfl

theorem present_ok (c : Chart P) (p : Option Pin) (j : Site P)
    (hp : ∀ i, p = some i ↔ c i = j) (l : List Pin) :
    j ∈ marked c l ↔ present p l = true := by
  cases p with
  | none => simp [marked,present,← hp]
  | some i => rw [← (hp i).mp rfl,marked_at]; simp [present]

def signPart (b t w : Bool) : ℂ := if t then phase b * pm w else 1

def inside (b : Bool) (l : List Pin) (y m : ℕ) (i : Pin) : ℂ :=
  if i ∈ l then signPart b (y.testBit i.val) (m.testBit i.val) / 2 else 1

def ray (z : ℕ → ℕ) (l : List Pin) (m : ℕ) (q : Bool) (p : Pin × ℕ) : ℂ :=
  if p.1 ∈ l then doubled (knobs z p.2) (m.testBit p.1.val ^^ q) else 1

def Port.shape (o : Port) (z : ℕ → ℕ) (l : List Pin) (m : ℕ) (q : Bool) :=
  (o.rays.map (ray z l m q)).prod

def outside (z : ℕ → ℕ) (b : Bool) (l t : List Pin) (y m : ℕ) (o : Port) : ℂ :=
  if present o.pin t then 1 else
    (signPart (!b) (tagged o.pin y) false * o.shape z l m false +
     signPart (!b) (tagged o.pin y) true * o.shape z l m true)/2

def compact (z : ℕ → ℕ) (b : Bool) (L : List Pin) (S : Sheet) (l t : List Pin)
    (y : ℕ) : ℂ :=
  ((states l).map fun m => (L.map (inside b l y m)).prod *
    (S.map (outside z b l t y m)).prod).sum

end Bilayer.Range
