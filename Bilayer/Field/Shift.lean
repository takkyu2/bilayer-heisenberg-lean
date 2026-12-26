module

public import Bilayer.Field.Span

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


theorem move_lft (m : ℕ) (i : Fin n) (A : Bath.Mat X) :
    move (part n m X) (atOne (leftIx m i) A) =
      onLeft (Fin n → X) (Fin m → X) (atOne i A) := by
  rw [atOne_op,atOne_op,onLeft_eq,← View.first_op,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  change ((fun j => x (rightIx n j)) = (fun j => y (rightIx n j)) ∧
    (∀ j, j ≠ i → x (leftIx m j) = y (leftIx m j))) ↔
    ∀ j, j ≠ leftIx m i → x j = y j
  constructor
  · rintro ⟨he,hw⟩ j hj
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=m)).surjective j
    cases j with
    | inl j => exact hw j (fun e => hj (by subst j; rfl))
    | inr j => exact congrFun he j
  · intro h
    refine ⟨funext fun j => h _ ?_,fun j hj => h _ ?_⟩
    · exact fun e => Sum.inr_ne_inl ((finSumFinEquiv (m:=n) (n:=m)).injective (show finSumFinEquiv (.inr j) = finSumFinEquiv (.inl i) from e))
    · exact fun e => hj (Sum.inl.inj ((finSumFinEquiv (m:=n) (n:=m)).injective (show finSumFinEquiv (.inl j) = finSumFinEquiv (.inl i) from e)))

theorem move_rgt (n : ℕ) (i : Fin m) (A : Bath.Mat X) :
    move (part n m X) (atOne (rightIx n i) A) =
      onRight (Fin n → X) (Fin m → X) (atOne i A) := by
  rw [atOne_op,atOne_op,onRight_eq,← View.last_op,← View.op_comp]
  apply move_view _ (fun _ => rfl)
  intro x y
  change ((fun j => x (leftIx m j)) = (fun j => y (leftIx m j)) ∧
    (∀ j, j ≠ i → x (rightIx n j) = y (rightIx n j))) ↔
    ∀ j, j ≠ rightIx n i → x j = y j
  constructor
  · rintro ⟨he,hw⟩ j hj
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=n) (n:=m)).surjective j
    cases j with
    | inr j => exact hw j (fun e => hj (by subst j; rfl))
    | inl j => exact congrFun he j
  · intro h
    refine ⟨funext fun j => h _ ?_,fun j hj => h _ ?_⟩
    · exact fun e => Sum.inl_ne_inr ((finSumFinEquiv (m:=n) (n:=m)).injective (show finSumFinEquiv (.inl j) = finSumFinEquiv (.inr i) from e))
    · exact fun e => hj (Sum.inr.inj ((finSumFinEquiv (m:=n) (n:=m)).injective (show finSumFinEquiv (.inr j) = finSumFinEquiv (.inr i) from e)))

end Bilayer.Field
