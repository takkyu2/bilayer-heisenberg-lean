module

public import Bilayer.Field.Join

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


/-- The loss on the final incomplete tile can depend on the original box. -/
theorem tiles [NeZero n] {F : Half I X} {p : I → ℝ} {a : ℝ}
    (fc : Rayleigh (grow F n).core (n*a + ∑ i, p i^2))
    (fp : ∀ i, NormBound (F.port i) (p i)) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ [NeZero k], Rayleigh (grow F k).core (k*a - C) := by
  let bill (i : Fin n) : ℝ :=
    |((i.val:ℝ) + 1)*a + totalSize (grow F (i.val+1)).core|
  refine ⟨∑ i, bill i,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hs : k ≤ n
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
      have b : bill ⟨j,by omega⟩ ≤ ∑ i, bill i :=
        Finset.single_le_sum (f := bill) (fun i _ => abs_nonneg _) (mem_univ _)
      apply (size_total _).lower.mono
      simp only [bill] at b
      push_cast
      linarith [le_abs_self (((j:ℝ)+1)*a + totalSize (grow F (j+1)).core)]
    · have hz : NeZero (k-n) := ⟨by omega⟩
      have hv := NeZero.pos n
      have h₁ := @ih (k-n) (by omega) hz
      have h₂ := join_bound (F := (grow F n).half true) (G := (grow F (k-n)).half false)
        fc h₁ (p:=p) (q:=p) (fun i => atOne_bound (fp i) _) (fun i => atOne_bound (fp i) _)
      apply resize (show n+(k-n) = k by omega)
      rw [← move_rayleigh (part n (k-n) X),chain_join]
      apply h₂.mono
      rw [Nat.cast_sub (by omega : n ≤ k)]
      simp only [sq]
      linarith

end Bilayer.Field
