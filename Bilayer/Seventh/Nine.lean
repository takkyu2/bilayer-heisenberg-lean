module

public import Bilayer.Seventh.Corners

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths Counted Diagram

variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}

def fringe (M : Finset (Rung n)) := M.filter fun j => degree M j ≠ 4

def allocate (M : Finset (Rung n)) (i : Rung n) : Seat → Rung n ⊕ Rung n
  | none => .inl (squareSite i none)
  | some (d,false) => .inl (squareSite i (some (d,false)))
  | some (d,true) =>
    if degree M (squareSite i (some (d,false))) = 4 then .inl (squareSite i (some (d,true)))
    else .inr (squareSite i (some (d,false)))

theorem allocate_inj (hn : 0 < n) (M : Finset (Rung n)) (i : Rung n) :
    Injective (allocate M i) := by
  have hs (a b : Seat) : squareSite i a = squareSite i b ↔ a = b := (squareSite_inj hn i).eq_iff
  rintro (_|⟨d,_|_⟩) (_|⟨e,_|_⟩)
  all_goals simp only [allocate]
  all_goals try split_ifs
  all_goals simp [hs]

theorem full (hn : 0 < n) (hd : degree M i = 4) : links i ⊆ M := by
  have h : links i ∩ M = links i :=
    eq_of_subset_of_card_le inter_subset_left (by rw [link_count hn]; exact hd.ge)
  exact h ▸ inter_subset_right

theorem nine (hn : 0 < n) (hi : i ∈ M) (hd : degree M i = 4) :
    9 ≤ M.card + (fringe M).card := by
  rw [← card_disjSum,show 9 = (univ : Finset Seat).card by decide]
  refine card_le_card_of_injOn (allocate M i) ?_ (allocate_inj hn M i).injOn
  rintro (_|⟨d,_|_⟩) _
  · exact inl_mem_disjSum.mpr (by rw [square_zero]; exact hi)
  · exact inl_mem_disjSum.mpr (full hn hd (square_link i d))
  rw [allocate]
  split
  next h => exact inl_mem_disjSum.mpr (full hn h (square_turn i d))
  next h =>
    exact inr_mem_disjSum.mpr (mem_filter.mpr ⟨full hn hd (square_link i d),h⟩)

end Bilayer.Triplet.Cluster.Marker
