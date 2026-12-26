module

public import Bilayer.Reduction.Cost
public import Bilayer.Reduction.Patch
public import XXZ.AtlasStation

/-! Two-layer interpretation of the checked arithmetic in XXZ.AtlasStation. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}

theorem contact_ok (B : Dots.Atlas.Book) (D s k c) :
    Comes D (Dots.Atlas.contact B D s k c) (fun w => full w (Dots.fromEdge c.edge) (Dots.tile k)) := by
  apply Comes.test
  intro hc
  have he := query_ok B D s (Dots.edgeKey c) k c.hint
  rw [eq_of_beq hc] at he
  exact he

theorem line_ok (B : Dots.Atlas.Book) (D s k l) :
    Comes D (Dots.Atlas.line B D s k l)
      (fun w => Dots.total (l.map Dots.Contact.edge) fun e => full w (Dots.fromEdge e) (Dots.tile k)) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a l ih => exact (contact_ok B D s k a).add ih

theorem station_lines (B D s l) :
    Comes D (Dots.Atlas.equations B D s l) (charges l) := by
  induction l with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons e l ih =>
    exact (eqn_value (e:=e) (line_ok B D s e.center e.terms)).add ih

def Covered (D : Dots.Index) (n : ℕ) (a : Dots.Atlas.Pages) (k : ℕ) :=
  ∀ᶠ w in large, ∃ z : ℝ, Amount D n a w z ∧ -(k:ℝ) * w.g ≤ z

theorem station_done {B v s l} (h : Dots.Atlas.testStation D n B v s l) :
    Covered D n (Dots.Atlas.spread l) (fee v) := by
  filter_upwards [relocate (E:=none) (station_lines B (D ∘ l.labels) s v) h,charges_bound v]
    with w hw hz
  exact ⟨_,hw,by rw [neg_mul]; exact (abs_le.mp hz).1⟩

theorem Covered.add {a b i j} (ha : Covered D n a i) (hb : Covered D n b j) :
    Covered D n (Dots.Atlas.join a b) (Nat.add i j) := by
  filter_upwards [ha,hb] with w hw h'
  obtain ⟨u,hu,hu'⟩ := hw
  obtain ⟨v,hv,hv'⟩ := h'
  refine ⟨_,hu.add hv,?_⟩
  rw [Nat.add_eq,Nat.cast_add,neg_add,add_mul]
  exact add_le_add hu' hv'

theorem Profits.add_covered {a b i} (ha : Profits D n a) (hb : Covered D n b i) :
    Covered D n (Dots.Atlas.join a b) i := by
  filter_upwards [ha,hb] with w hw h'
  obtain ⟨u,hu,hu'⟩ := hw
  obtain ⟨v,hv,hv'⟩ := h'
  exact ⟨_,hu.add hv,hv'.trans (le_add_of_nonneg_left hu')⟩

end XY.Square.Layers.Atlas
