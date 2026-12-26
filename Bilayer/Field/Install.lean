module

public import Bilayer.Field.Bias
public import XXZ.FilmVariational

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


def pointSum (w : ℕ) : Bath.Mat (Board w 1) :=
  ∑ i : Fin w, dot 0 i 0

def extend (w m : ℕ) := Strip.issue m (fun _ => pointSum w)

theorem set_source (w m : ℕ) :
    move (stack w m) (extend w m) = midGrid w m (source w m) := by
  have h (i : Starts m 1) : index i (0 : Fin 1) = (i : Fin m) := rfl
  simp only [extend,Strip.issue,lift_insert,pointSum,map_sum,lift_dot,stack_dot,h,source]
  exact Finset.sum_comm

theorem test_source (m w : ℕ) [NeZero w] (z : Fin n) {j : Weights} (hj : ∀ a, 0 ≤ j a)
    (K A : Data n) (s : ℝ) :
    move (stack w m) (Film.test w m z j K A - s • extend w m) =
      (grow (magnet j m s) w).strip (cap m z j K A false) (cap m z j K A true) := by
  rw [map_sub,map_smul,test_strip _ _ _ hj,set_source,split_strip _ (cap m z j K A),
    split_strip _ (cap m z j K A),core_eq,map_sub,map_smul]
  have h : ∀ b, endTerm (grow (magnet j m s) w) (cap m z j K A b) b =
      endTerm (grow (line j m) w) (cap m z j K A b) b := fun _ => rfl
  simp only [h]
  abel

end Bilayer.Field
