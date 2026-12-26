module

public import Bilayer.Weighted.Anchor

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

variable {L : Records} {k : ℕ} {F : ℕ → Rows}

/-! # Replacing short lists of like degree by a single layer

This prevents products involving a high degree from multiplying
the number of empty summands in the lower degrees.
-/

def flattenPlan (m : ℕ) (V : Plan) := rebuild m (fun j => layerRows j V) V

theorem flatten_calc (m n : ℕ) (z t : ℝ) (V : Plan) :
    interpret n z t (flattenPlan m V) = interpret n z t V :=
  LocalMatch.recover (fun _ _ _ _ => rfl) _ _ _

theorem Paid.flat (hr : Domain s z t) (h : Paid s n z t V) (m : ℕ) :
    Paid s n z t (flattenPlan m V) := paid_rebuild hr h m _

theorem flatten_origin {b : Item} {e : Entry} (ha : b ∈ flattenPlan m V) (he : e ∈ table b.rows) :
    ∃ a ∈ V, e ∈ table a.rows := by
  rcases List.mem_append.mp ha with h|h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    change e ∈ table (layerRows j V) at he
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp he
    obtain ⟨a,ha,hb⟩ := List.mem_flatMap.mp hp
    refine ⟨a,ha,List.mem_map_of_mem ?_⟩
    split at hb
    · exact hb
    simp at hb
  exact ⟨b,(List.mem_filter.mp h).1,he⟩

theorem AtSide.flat {p r : Cell} (h : AtSide c p r V) (m : ℕ) :
    AtSide c p r (flattenPlan m V) := by
  simp only [AtSide,Item.Side,usable_iff,occupied_iff,avoids_iff] at h ⊢
  intro b hb
  refine ⟨?_,?_,?_⟩ <;> intro e he <;> obtain ⟨a,ha,h₀⟩ := flatten_origin hb he
  · exact (h a ha).1 e h₀
  · exact (h a ha).2.1 e h₀
  exact (h a ha).2.2 e h₀

theorem Spans.flat (h : Spans c V) (m : ℕ) : Spans c (flattenPlan m V) := by
  simp only [Spans,Item.Spans,usable_iff,occupied_iff] at h ⊢
  intro b hb
  refine ⟨?_,?_,?_⟩ <;> intro e he <;> obtain ⟨a,ha,h₀⟩ := flatten_origin hb he
  · exact (h a ha).1 e h₀
  · exact (h a ha).2.1 e h₀
  exact (h a ha).2.2 e h₀

def lossAt (m : ℕ) (L : Records) :=
  rawLoss (flattenPlan m (xs L)) (flattenPlan m (ys L)) (flattenPlan m (ws L))

def effect (m k : ℕ) (F : ℕ → Rows) (L : Records) :=
  columnPlan k F (flattenPlan m (xs L)) (flattenPlan m (ys L)) (flattenPlan m (ws L))

theorem Ready.effect_eq (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (hf : LocalMatch k F (lossAt m L)) :
    Valid n z t (runPlan s (effect m k F L)) ∧
    copies n (calcSum n z t (runPlan s (effect m k F L))) =
      (2:ℂ) • vacuumColumn z (centre n z t (Compact.expand (raw L))) := by
  obtain ⟨ha,hb,hw⟩ := h.ends
  refine ⟨paid_iff.mp (paid_column hc hr (ha.flat m) (hb.flat m) (hw.flat m)
    (Paid.flat hr (sides_paid hr _ _ _) _) (Paid.flat hr (sides_paid hr _ _ _) _)
    (Paid.flat hr (sides_paid hr _ _ _) _) k F),?_⟩
  obtain ⟨hx,hy,hz⟩ := h.actual hs hc hr.pos t
  rw [calc_eq,effect,calc_column hc hr.pos t (ha.flat m) (hb.flat m) (hw.flat m) hf,
    flatten_calc,flatten_calc,flatten_calc,← formula hr.pos (east_ne n) hx hy hz,map_smul,
    vacuum_eq z (show Invariant (centre n z t (Compact.expand (raw L))) from invariant_copies _)]

end Bilayer.Triplet.Cluster.Diagram.Weighted
