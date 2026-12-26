module

public import Bilayer.Field.Shift

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


theorem join_lft (m : ℕ) (F : Half I X) (i : Span n) :
    move (part n m X) (rung F (fromIx (hlft m i)) (toIx (hlft m i))) =
      onLeft (Fin n → X) (Fin m → X) (rung F (fromIx i) (toIx i)) := by
  have h₁ : fromIx (hlft m i) = leftIx m (fromIx i) := rfl
  have h₂ : toIx (hlft m i) = leftIx m (toIx i) := rfl
  simp only [rung,h₁,h₂,map_sum,map_mul,move_lft]

theorem join_rgt (n : ℕ) (F : Half I X) (i : Span m) :
    move (part n m X) (rung F (fromIx (hrgt n i)) (toIx (hrgt n i))) =
      onRight (Fin n → X) (Fin m → X) (rung F (fromIx i) (toIx i)) := by
  have h₁ : fromIx (hrgt n i) = rightIx n (fromIx i) := rfl
  have h₂ : toIx (hrgt n i) = rightIx n (toIx i) := by
    apply Fin.ext; simp [toIx,hrgt,rightIx,Nat.add_assoc]
  simp only [rung,h₁,h₂,map_sum,map_mul,move_rgt]

theorem join_seam [NeZero n] [NeZero m] (F : Half I X) :
    move (part n m X) (rung F (fromIx (seam n m)) (toIx (seam n m))) =
      ∑ a, atOne (lastIx n) (F.port a) ⊗ₖ atOne (0 : Fin m) (F.port a) := by
  have h₁ : fromIx (seam n m) = leftIx m (lastIx n) := rfl
  have h₂ : toIx (seam n m) = rightIx n 0 := by
    apply Fin.ext; simp [toIx,seam,rightIx]; have := NeZero.pos n; omega
  simp only [rung,h₁,h₂,map_sum,map_mul,move_lft,move_rgt,tensor_lr]

theorem chain_join [NeZero n] [NeZero m] (F : Half I X) :
    move (part n m X) (grow F (n+m)).core =
      Bath.join ((grow F n).half true) ((grow F m).half false) := by
  change move (part n m X) ((∑ i : Fin (n+m), atOne i F.core) -
    ∑ i : Span (n+m), rung F (fromIx i) (toIx i)) = _
  rw [split_sites,split_span]
  simp only [map_sub,map_add,map_sum,join_lft,join_rgt,join_seam,move_lft,move_rgt,
    Bath.join,Slab.half,grow,tip,Bool.false_eq_true,ite_false,ite_true]
  rw [← onLeft_eq,← onRight_eq]
  simp only [map_sub,map_sum]
  abel

end Bilayer.Field
