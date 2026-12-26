module

public import XXZ.FilmEnds

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


/-! # Unequal cuts of an open chain -/

def part (n m : ℕ) (X : Type) : (Fin (n+m) → X) ≃ (Fin n → X) × (Fin m → X) :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

def leftIx (m : ℕ) (i : Fin n) := Fin.castAdd m i
def rightIx (n : ℕ) (i : Fin m) := Fin.natAdd n i

def hlft (m : ℕ) (i : Span n) : Span (n+m) :=
  ⟨i,by have : i.val < n-1 := i.isLt; omega⟩
def hrgt (n : ℕ) (i : Span m) : Span (n+m) :=
  ⟨n+i.val,by have : i.val < m-1 := i.isLt; omega⟩

def seam (n m : ℕ) [NeZero n] [NeZero m] : Span (n+m) :=
  ⟨n-1,by have := NeZero.pos m; have := NeZero.pos n; omega⟩

def pieces (n m : ℕ) [NeZero n] [NeZero m] : (Span n ⊕ Span m) ⊕ Unit ≃ Span (n+m) :=
  Equiv.ofBijective (Sum.elim (Sum.elim (hlft m) (hrgt n)) (fun _ => seam n m)) (by
    have := NeZero.pos n
    have := NeZero.pos m
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp only [Span,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit]; omega⟩
    rintro ((i|i)|⟨⟩) ((j|j)|⟨⟩) he <;>
      simp only [Sum.elim_inl,Sum.elim_inr,hlft,hrgt,seam,
        Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,Fin.ext_iff] at he ⊢ <;>
      unfold Span at * <;> omega)

theorem split_span [NeZero n] [NeZero m] {M : Type} [AddCommMonoid M] (f : Span (n+m) → M) :
    ∑ i, f i = (∑ i, f (hlft m i)) + (∑ i, f (hrgt n i)) + f (seam n m) := by
  rw [← Equiv.sum_comp (pieces n m),Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit)]
  rfl

theorem split_sites {M : Type} [AddCommMonoid M] (f : Fin (n+m) → M) :
    ∑ i, f i = ∑ i, f (leftIx m i) + ∑ j, f (rightIx n j) := by
  rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  rfl

end Bilayer.Field
