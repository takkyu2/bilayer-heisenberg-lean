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


theorem physical (w m : ℕ) [NeZero w] {j : Weights} (hj : ∀ a, 0 ≤ j a) (g : ℝ) :
    move (stack w m) (Strip.issue m (fun _ => interior w j) +
      (Strip.issue m (vertical w j g) + Strip.issue m (fun _ => across w j))) =
        midGrid w m (grow (track j g m) w).core := by
  rw [map_add,map_add,set_interior,set_vertical,set_across,track_core hj]
  simp only [links,map_neg,map_sum,map_add,map_smul,neg_add,Finset.sum_add_distrib]
  rw [add_comm]
  congr 2 <;> first | exact sum_comm | (congr 1; exact sum_comm)

def display (w m : ℕ) [NeZero w] (z : Fin n) (j : Weights) (g : ℝ)
    (K A : Data n) : Bath.Mat (Board w m) :=
  Strip.issue m (fun _ => interior w j) +
    (Strip.issue m (vertical w j g) + Strip.issue m (fun _ => across w j)) +
    Strip.issue m (rim w z j K A)

theorem install (m w : ℕ) [NeZero w] (z : Fin n) {j : Weights} (hj : ∀ a, 0 ≤ j a)
    (g : ℝ) (K A : Data n) :
    move (stack w m) (display w m z j g K A) =
      (grow (track j g m) w).strip (cap m z j K A false) (cap m z j K A true) := by
  rw [display,map_add,physical w m hj,set_rim,split_strip _ (cap m z j K A)]
  exact congrArg _ (sum_congr rfl fun b _ => assemble m w z hj K A b)

end Bilayer.Ladder
