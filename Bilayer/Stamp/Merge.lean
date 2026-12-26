module

public import Bilayer.Stamp.Term

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {α : Cell → R}

def sumAt (α : Cell → R) (z : ℝ) (T : List Term) := (T.map (joinedAt α z)).sum

theorem sumAt_cons (e : Term) (T : List Term) : sumAt α z (e::T) = joinedAt α z e + sumAt α z T :=
  List.sum_cons

theorem sumAt_push (T : List Term) (e : Term) :
    sumAt α z (pushTerm T e) = joinedAt α z e + sumAt α z T := by
  cases T with
  | nil => cases e <;> rfl
  | cons u T =>
    cases u <;> cases e <;> try rfl
    rw [pushTerm]
    split
    next h =>
      subst_vars
      simp only [sumAt_cons,joinedAt,joined,Int.cast_add,add_smul,smul_add]
      abel
    rfl

theorem sumAt_fold (T U : List Term) :
    sumAt α z (T.foldl pushTerm U) = sumAt α z T + sumAt α z U := by
  induction T generalizing U with
  | nil => simp [sumAt]
  | cons e T ih =>
    rw [List.foldl_cons,ih,sumAt_push,sumAt_cons]
    abel

theorem parsed (T : Rows) : sumAt α z (T.map parse) = amountAt α z T := by
  induction T with
  | nil => rfl
  | cons e T ih => rw [List.map_cons,sumAt_cons,ih,amountAt_cons,parse_eval]

theorem merged (T : Rows) : sumAt α z (mergeTerms T) = amountAt α z T := by
  rw [mergeTerms,sumAt_fold,show sumAt α z [] = 0 from rfl,add_zero,← parsed]
  exact ((sorted_perm _).map (joinedAt α z)).sum_eq

end Bilayer.Triplet.Cluster.Stamp
