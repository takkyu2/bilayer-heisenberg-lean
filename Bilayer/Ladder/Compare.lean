module

public import Bilayer.Ladder.Cut
public import Bilayer.Ladder.Grid
public import XXZ.FilmVariational

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


theorem compare [NeZero m] {Y : Type} [Fintype Y] [DecidableEq Y] {j : Weights}
    (hj : ∀ a, 0 ≤ j a) {g u : ℝ}
    (hc : Rayleigh (periodic j g (n+1)) (2*u*(n+1:ℝ)^2))
    {A B : Half (Slots (2*(n+1))) Y}
    (ha : Controlled (root j) A) (hb : Controlled (root j) B) :
    Rayleigh ((grow (track j g (2*(n+1))) m).strip A B)
      (m * (2*u*(n+1:ℝ) - 6 * ∑ a, j a)) := by
  refine Field.chain (n:=n+1) (m:=m) (F:=track j g (2*(n+1))) (p:=root j)
    (a:=2*u*(n+1:ℝ) - 6 * ∑ a, j a) ?_ (fun i => line_norm j i) ha hb
  apply (cut hj hc).mono
  rw [root_sum hj]
  push_cast
  exact le_of_eq (by ring)

end Bilayer.Ladder
