module

public import Bilayer.Stamp.Move

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

variable {p : ℕ} {a : Item}

theorem dot_sent (hp : Visible c n p) (hz : 0 < z) (t : ℝ)
    (hu : usable c (table a.rows)) :
    dot (plot n) z t (rename (labelled p) a) = transfer (atPt n p) (a.eval n z t) := by
  rw [dot,rename]
  simp only [transfer_rows hp hz hu,transfer,Item.eval,atPt,map_smul]

theorem read_sent (hp : Visible c n p) (hz : 0 < z) (t : ℝ)
    (hu : ∀ a ∈ V, usable c (table a.rows)) :
    readAt (plot n) z t (sent p V) = transfer (atPt n p) (interpret n z t V) := by
  induction V with
  | nil => rw [show sent p [] = [] by rfl,readAt_empty,calc_empty,transfer,map_zero,map_zero]
  | cons a V ih =>
    rw [sent,List.map_cons,← sent,readAt_cons,dot_sent hp hz t (hu _ (by simp)),
      ih (fun _ ha => hu _ (List.mem_cons_of_mem _ ha)),calc_cons']
    simp only [transfer,map_add]

theorem sent_valid (hp : Visible c n p) (hz : 0 < z) (h : Paid s n z t V)
    (hu : ∀ a ∈ V, usable c (table a.rows)) :
    ValidAt s (plot n) z t (sent p V) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  rw [dot_sent hp hz t (hu b hb),total_transfer]
  exact h b hb
end Bilayer.Triplet.Cluster.Stamp
