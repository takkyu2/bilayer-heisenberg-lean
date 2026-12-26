module

public import Bilayer.Duplex.Equilibrium
public import Bilayer.Duplex.Patch

/-! Two affine tests of each stationary observable, within the same state. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Dots (Index testR sumR blank tile)
open Dots.Atlas (Script Slice Pages)

structure Constraint where
  key : ℕ
  initial : ℤ
  final : ℤ
  horizontal : List ℕ
  vertical : List ℕ

def foot (k : ℕ) := Dots.pixel (Nat.land (Nat.shiftRight k 7) 1023)
def groundEdge (k : ℕ) : Dots.Edge := (foot (k/2),k%2 == 1)
def post (k : ℕ) := proj (foot k)

def Constraint.valid (e : Constraint) :=
  let B := tile e.key
  let l := e.horizontal.map groundEdge
  let r := e.vertical.map post
  Dots.validTile B && Dots.odd B && decide l.Nodup && covers B.2 l &&
    decide r.Nodup && crosses B.2 r

def Constraint.cost (e : Constraint) : ℕ :=
  (e.final-e.initial).natAbs * e.vertical.length * (2 * width (tile e.key))

def Constraint.amount (e : Constraint) (side : Bool) (w : World) :=
  let A := lateral (e.horizontal.map groundEdge) w (tile e.key)
  let R := transverse (e.vertical.map post) w (tile e.key)
  if side then (((500*e.final:ℤ):ℝ) * A + ((11*e.final:ℤ):ℝ) * R)
  else (e.initial:ℝ)*A

def costOf : List Constraint → ℕ
  | [] => 0
  | a::l => Nat.add a.cost (costOf l)

def actual (l : List Constraint) (side : Bool) (w : World) :=
  Dots.total l fun e => e.amount side w

theorem Constraint.bound (e : Constraint) (h : e.valid) :
    ∀ᶠ w in large, |(11-500*w.g)*e.amount false w+w.g*e.amount true w| ≤
      |w.g*(11-500*w.g)| * (e.cost:ℝ) := by
  simp only [Constraint.valid,Bool.and_eq_true,decide_eq_true_eq] at h
  have ht := equilibrium (Dots.valid_tile h.1.1.1.1.1) h.1.1.1.1.2 h.1.1.1.2 h.1.1.2 h.1.2 h.2
  filter_upwards [ht] with w hw
  let q := transverse (e.vertical.map post) w (tile e.key)
  have ha : (11-500*w.g)*e.amount false w+w.g*e.amount true w =
      w.g*(11-500*w.g)*((e.final:ℝ)-e.initial)*q := by
    simp only [Constraint.amount,ite_true,Bool.false_eq_true,ite_false,Int.cast_mul,
      Int.cast_ofNat,eq_neg_of_add_eq_zero_left hw.1,q]
    ring
  rw [ha,abs_mul,abs_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)).trans ?_) (abs_nonneg _)
  simp only [Constraint.cost,List.length_map,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs,
    Int.cast_sub,Nat.cast_ofNat,mul_assoc,le_refl]

theorem actual_bound {l : List Constraint} (h : l.all Constraint.valid) :
    ∀ᶠ w in large, |(11-500*w.g)*actual l false w+w.g*actual l true w| ≤
      |w.g*(11-500*w.g)| * (costOf l:ℝ) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => by simp [actual,Dots.total,costOf]
  | cons a l ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    filter_upwards [a.bound h.1,ih h.2] with w hw ha
    simp only [actual,Dots.total_cons,costOf,Nat.add_eq,Nat.cast_add,mul_add] at ha ⊢
    rw [add_add_add_comm]
    exact (abs_add_le ..).trans (add_le_add hw ha)

end XY.Square.Layers.Both.Atlas
