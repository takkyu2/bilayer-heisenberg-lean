module

public import Bilayer.Ladder.Jump

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


/-- Periodic square of side n, two interleaved layers. This positive-step
    convention is used only for the eventually large physical boxes. -/
def periodic (j : Weights) (g : ℝ) (n : ℕ) [NeZero n] : Bath.Mat (Grid n (2*n)) :=
  -((∑ h : Fin n, ∑ p : Fin n, g • edge j (slot p false) (slot p true) h h) +
    (∑ h : Fin n, ∑ p : Fin n, ∑ b, edge j (slot p b) (slot (Film.next p) b) h h) +
    ∑ h : Fin n, ∑ a : Fin (2*n), edge j a a h (Film.next h))

theorem cut {j : Weights} (hj : ∀ a, 0 ≤ j a) {g u : ℝ}
    (hc : Rayleigh (periodic j g (n+1)) u) :
    Rayleigh (grow (track j g (2*(n+1))) (n+1)).core (u-4*(n+1 : ℕ)*(∑ a, j a)) := by
  let B := lastIx (n+1)
  have hh (h : Fin (n+1)) :
      Rayleigh (∑ b, edge j (slot B b) (slot 0 b) h h) (-(2*(∑ a, j a))) := by
    simpa using Rayleigh.sum univ (fun b => edge j (slot B b) (slot 0 b) h h)
      (fun _ => -(∑ a, j a)) (fun b _ => edge_bound hj _ _ _ _)
  have hv := rows_bound (fun p : Fin (2*(n+1)) => edge_bound hj p p B 0)
  have h := (hc.add (rows_bound hh)).add hv
  convert h using 1
  · rw [track_core hj,periodic]
    simp_rw [links_split,fun h : Fin (n+1) =>
      sum_next (n:=n) (fun p q => ∑ b, edge j (slot p b) (slot q b) h h)]
    rw [sum_next (n:=n) (fun h l => ∑ a : Fin (2*(n+1)), edge j a a h l)]
    simp only [sum_add_distrib]
    unfold B
    abel
  · push_cast
    ring

end Bilayer.Ladder
