module

public import Bilayer.Twelve.Check
public import Bilayer.Twelve.Deck

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Split the independent kernel checks into small batches. -/

theorem verify_append {p : Route} {W V : List Mask4} {X Y : List ℕ}
    (h : verifyImages p W X) (k : verifyImages p V Y) : verifyImages p (W++V) (X++Y) := by
  induction W generalizing X with
  | nil =>
    cases X with
    | nil => exact k
    | cons => simp [verifyImages] at h
  | cons w W ih =>
    cases X with
    | nil => simp [verifyImages] at h
    | cons x X =>
      rw [verifyImages,Bool.and_eq_true] at h
      rw [List.cons_append,List.cons_append,verifyImages,Bool.and_eq_true]
      exact ⟨h.1,ih h.2⟩

end Bilayer.Block.Twelve
