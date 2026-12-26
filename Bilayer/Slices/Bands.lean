module

public import Bilayer.Slices.Response

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {a b : Item} {V W X Y Z : Plan} {L : Records}

/-! # Applying the regrouped formula to a verified list of records -/

variable {k : ℕ} {F : ℕ → Rows}

def bands (m : ℕ) (V : Plan) := separate (flattenPlan m V)

theorem eval_bands (m n : ℕ) (z t : ℝ) (V : Plan) :
    interpret n z t (bands m V) = interpret n z t V := by
  rw [bands,eval_separate,flatten_calc]

theorem side_bands {p r : Cell} (h : AtSide c p r V) (m : ℕ) :
    AtSide c p r (bands m V) := by
  simp only [AtSide,Item.Side,usable_iff,occupied_iff,avoids_iff] at h ⊢
  intro b hb
  refine ⟨?_,?_,?_⟩ <;> intro e he <;> obtain ⟨b',hb',he'⟩ := in_separate hb he <;>
    obtain ⟨a,ha,h₀⟩ := flatten_origin hb' he'
  · exact (h a ha).1 e h₀
  · exact (h a ha).2.1 e h₀
  exact (h a ha).2.2 e h₀

theorem span_bands (h : Spans c V) (m : ℕ) : Spans c (bands m V) := by
  simp only [Spans,Item.Spans,usable_iff,occupied_iff] at h ⊢
  intro b hb
  refine ⟨?_,?_,?_⟩ <;> intro e he <;> obtain ⟨b',hb',he'⟩ := in_separate hb he <;>
    obtain ⟨a,ha,h₀⟩ := flatten_origin hb' he'
  · exact (h a ha).1 e h₀
  · exact (h a ha).2.1 e h₀
  exact (h a ha).2.2 e h₀

def kernelPlan (m : ℕ) (L : Records) :=
  rawLoss (bands m (xs L)) (bands m (ys L)) (bands m (ws L))

def response (m k : ℕ) (F : ℕ → Rows) (L : Records) :=
  responsePlan k F (bands m (xs L)) (bands m (ys L)) (bands m (ws L))

theorem response_eq (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (hf : LocalMatch k F (kernelPlan m L)) :
    Valid n z t (runPlan s (response m k F L)) ∧
    copies n (calcSum n z t (runPlan s (response m k F L))) =
      (2:ℂ) • vacuumColumn z (centre n z t (Compact.expand (raw L))) := by
  obtain ⟨ha,hb,hw⟩ := h.ends
  refine ⟨paid_iff.mp (paid_response hc hr (side_bands ha m) (side_bands hb m) (span_bands hw m)
    (paid_separate hr _ _) (paid_separate hr _ _)
    (paid_separate hr _ _) k F),?_⟩
  obtain ⟨hx,hy,hz⟩ := h.actual hs hc hr.pos t
  rw [calc_eq,response,eval_response hc hr.pos t (side_bands ha m) (side_bands hb m) (span_bands hw m) hf,
    eval_bands,eval_bands,eval_bands,← formula hr.pos (east_ne n) hx hy hz,map_smul,
    vacuum_eq z (show Invariant (centre n z t (Compact.expand (raw L))) from invariant_copies _)]

end Bilayer.Triplet.Cluster.Diagram.Slices
