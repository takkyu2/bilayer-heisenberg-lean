module

public import Bilayer.Field.Bias
public import XXZ.FilmAssembly

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


/-! Two consecutive columns at an even start form one rung. Within
    either physical sheet a horizontal step has length two. -/

def weight (g : ℝ) (b : Bool) : ℝ := if b then 0 else g

def track (j : Weights) (g : ℝ) (m : ℕ) : Half (Slots m) (Row m) :=
  ⟨-((∑ i : Span m, weight g (Strip.shift false i.val) • touch j (fromIx i) (toIx i)) +
      ∑ i : Starts m 3, touch j (index i 0) (index i 2)), (line j m).port⟩

def links (j : Weights) (g : ℝ) (m : ℕ) (h : Fin n) : Bath.Mat (Grid n m) :=
  (∑ i : Span m, weight g (Strip.shift false i.val) • edge j (fromIx i) (toIx i) h h) +
  ∑ i : Starts m 3, edge j (index i 0) (index i 2) h h

theorem track_core {j : Weights} (hj : ∀ a, 0 ≤ j a) (g : ℝ) (m n : ℕ) [NeZero n] :
    (grow (track j g m) n).core =
      -((∑ h : Fin n, links j g m h) + ∑ i : Span n, ∑ p : Fin m, edge j p p (fromIx i) (toIx i)) := by
  have hr (h k : Fin n) : Film.rung (track j g m) h k = ∑ p, edge j p p h k :=
    rung_edge hj _ _ _
  simp only [grow,hr]
  simp only [track,links,touch,map_neg,map_sum,map_add,map_smul,map_mul,sideSpin,edge,
    Finset.sum_add_distrib,Finset.sum_neg_distrib,neg_add,sub_eq_add_neg]

def across (w : ℕ) (j : Weights) : Bath.Mat (Board w 3) :=
  -(∑ h : Fin w, link j 0 2 h h)

def vertical (w : ℕ) (j : Weights) (g : ℝ) (b : Bool) : Bath.Mat (Board w 2) :=
  weight g b • neighbor w j

theorem set_across (w m : ℕ) (j : Weights) :
    move (stack w m) (Strip.issue m (fun _ => across w j)) =
      -(∑ i : Starts m 3, ∑ h : Fin w, midGrid w m (edge j (index i 0) (index i 2) h h)) := by
  simp only [Strip.issue,lift_insert,across,map_sum,map_neg,lift_link,stack_link,
    Finset.sum_neg_distrib]

theorem set_vertical (w m : ℕ) (j : Weights) (g : ℝ) :
    move (stack w m) (Strip.issue m (vertical w j g)) =
      -(∑ i : Span m, ∑ h : Fin w,
          weight g (Strip.shift false i.val) • midGrid w m (edge j (fromIx i) (toIx i) h h)) := by
  have h (i : Starts m 2) : index i (0 : Fin 2) = fromIx (n := m) i := rfl
  have l (i : Starts m 2) : index i (1 : Fin 2) = toIx (n := m) i := rfl
  simp only [Strip.issue,lift_insert,vertical,neighbor,map_sum,map_neg,map_smul,lift_link,
    stack_link,h,l,smul_neg,Finset.smul_sum,Finset.sum_neg_distrib]
  rfl

end Bilayer.Ladder
