module

public import Bilayer.Ladder.Band

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


def slot (p : Fin n) (b : Bool) : Fin (2*n) :=
  ⟨2*p.val + b.toNat, by cases b <;> simp; omega⟩

def splitSlot (n : ℕ) : Fin n × Bool ≃ Fin (2*n) where
  toFun i := slot i.1 i.2
  invFun i := (⟨i.val/2, by omega⟩, decide (i.val%2 = 1))
  left_inv := by
    rintro ⟨i,b⟩
    apply Prod.ext
    · ext
      cases b <;> simp [slot]; omega
    cases b <;> simp [slot]
  right_inv := by
    intro i
    ext
    simp only [slot]
    by_cases h : i.val%2 = 1 <;> simp [h] <;> omega

theorem slots {M : Type} [AddCommMonoid M] (f : Fin (2*n) → M) :
    ∑ i, f i = ∑ p : Fin n, ∑ b, f (slot p b) := by
  rw [← (splitSlot n).sum_comp f,Fintype.sum_prod_type]
  rfl

def start (p : Fin n) : Span (2*n) := ⟨2*p.val, by omega⟩

theorem start_inj (n : ℕ) : Function.Injective (start (n:=n)) := by
  intro i j h
  exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (congrArg Fin.val h))

theorem starts {M : Type} [AddCommGroup M] [Module ℝ M] (g : ℝ)
    (f : Fin (2*n) → Fin (2*n) → M) :
    (∑ i : Span (2*n), weight g (Strip.shift false i.val) • f (fromIx i) (toIx i)) =
      ∑ p : Fin n, g • f (slot p false) (slot p true) := by
  symm
  apply Fintype.sum_of_injective start (start_inj n)
  · intro i hi
    have he : i.val % 2 ≠ 0 := by
      intro hc
      have : i.val < 2*n-1 := i.isLt
      exact hi ⟨⟨i.val/2,by omega⟩, Fin.ext (by simp [start]; omega)⟩
    simp [weight,Strip.shift,he]
  intro i
  have he : Strip.shift false (start i).val = false := by simp [Strip.shift,start]
  rw [he]
  rfl

end Bilayer.Ladder
