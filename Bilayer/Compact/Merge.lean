module

public import Bilayer.Compact.Input

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

/-! # Exact addition of two lists of matching coefficients

Merging decreases the number of comparisons on previously sorted rows.
Neither sortedness nor injectivity of the sorting key is used in the proof.
-/

def joinRank (e : Row) := stamp e.2 * 2654435761 % 4294967291

def interleave : ℕ → Rows → Rows → Rows
  | 0,T,U => T ++ U
  | _+1,[],U => U
  | _+1,e::T,[] => e::T
  | k+1,e::T,f::U =>
    if Nat.ble (joinRank f) (joinRank e) then e :: interleave k T (f::U)
    else f :: interleave k (e::T) U

theorem interleave_perm (k : ℕ) (T U : Rows) : (interleave k T U).Perm (T ++ U) := by
  induction k generalizing T U with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    cases T with
    | nil => exact List.Perm.refl _
    | cons e T =>
      cases U with
      | nil => simp [interleave]
      | cons f U =>
        rw [interleave]
        split
        · exact List.Perm.cons e (ih _ _)
        exact (List.Perm.cons f (ih _ _)).trans List.perm_middle.symm

def merge (T U : Rows) : Rows :=
  (((interleave 1000000 T U).foldl push []).filter fun e => decide (e.1 ≠ 0)).reverse

theorem value_perm {T U : Rows} (h : T.Perm U) (n : ℕ) (z : ℝ) :
    value n z T = value n z U :=
  ((h.map castRow).map fun e : Entry => (e.1:ℂ) • localNet n z e.2).sum_eq

theorem value_merge (T U : Rows) (n : ℕ) (z : ℝ) :
    value n z (merge T U) = value n z (T++U) := by
  have hz (S : Rows) : value n z (S.filter fun e => decide (e.1 ≠ 0)) = value n z S := by
    induction S with
    | nil => rfl
    | cons e S ih =>
      rw [List.filter_cons,value_cons]
      split
      · rw [value_cons,ih]
      next h => simp only [decide_eq_true_eq,not_not] at h; rw [ih,h]; simp
  rw [merge,value_perm (List.reverse_perm _),hz,value_fold,show value n z [] = 0 from rfl,
    add_zero,value_perm (interleave_perm _ _ _)]

def eqRows : Rows → Rows → Bool
  | [],[] => true
  | e::T,f::U => decide (e.1 = f.1) && samePairs e.2 f.2 && eqRows T U
  | _,_ => false

theorem eqRows_iff (T U : Rows) : eqRows T U ↔ T = U := by
  induction T generalizing U with
  | nil => cases U <;> simp [eqRows]
  | cons e T ih =>
    cases U with
    | nil => simp [eqRows]
    | cons f U => simp [eqRows,ih,same_iff,Prod.ext_iff]

end Bilayer.Triplet.Cluster.Diagram.Compact
