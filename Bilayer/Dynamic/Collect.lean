module

public import Bilayer.Dynamic.Expansion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Collect terms while preserving the evaluated correlation -/

namespace Lin

def placeTerm (a : Term) : Lin → Lin
  | [] => [a]
  | b::L =>
    if a.1 = b.1 ∧ a.2.1 = b.2.1 then (a.1,a.2.1,a.2.2+b.2.2)::L
    else if a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 < b.2.1 then a::b::L
    else b :: placeTerm a L

def compact (L : Lin) := (L.foldr placeTerm []).filter fun t => decide (t.2.2 ≠ 0)

variable {u : Wave (box n g)}

theorem val_place (a : Term) (L : Lin) :
    val u (placeTerm a L) = obs u a.1 * g^a.2.1 * a.2.2 + val u L := by
  induction L with
  | nil => rw [placeTerm,val_cons]
  | cons b L ih =>
    rw [placeTerm,val_cons]
    split
    next h =>
      rw [val_cons,Int.cast_add,h.1,h.2,mul_add,add_assoc]
    next =>
      split
      · rw [val_cons,val_cons]
      · rw [val_cons,ih]; abel

@[simp] theorem val_compact (L : Lin) : val u (compact L) = val u L := by
  unfold compact
  have hh (A : Lin) : val u (A.filter fun t => decide (t.2.2 ≠ 0)) = val u A := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      by_cases ha : a.2.2 = 0 <;> simp [ha,val_cons] <;> simpa using ih
  rw [hh]
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons,val_place,ih,val_cons]

end Lin
end Bilayer.Dynamic
