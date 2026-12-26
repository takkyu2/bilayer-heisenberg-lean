module

public import Bilayer.Overlap.Merge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {L : Records} {T U : Rows}

/-! # The overlap-aware value of an anchored plan -/

def adjust (a : Item) : Item := ⟨a.deg,a.rows,fun s => grouped s a.deg a.rows⟩

def reprice (V : Plan) : Plan := V.map adjust

theorem reprice_eval (n : ℕ) (z t : ℝ) (V : Plan) :
    interpret n z t (reprice V) = interpret n z t V := by
  simp only [interpret,reprice,List.map_map,comp_def,Item.eval,adjust]
  rfl

theorem paid_reprice (h : Domain s z t) (n : ℕ) (V : Plan) :
    Paid s n z t (reprice V) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  rw [Item.Paid,Item.eval,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg h.nonneg]
  exact grouped_bound h _ _

def budget (s : Units) (m : ℕ) (V : Plan) := sumPlan s (reprice (flattenPlan m V))

theorem budget_bound (h : Domain s z t) (m n : ℕ) (V : Plan) :
    total (interpret n z t V) ≤ cash (budget s m V) := by
  simpa only [budget,reprice_eval,flatten_calc] using
    (paid_reprice h n (flattenPlan m V)).sum_bound

theorem profile (h : Ready c L) (hs : limited c) (hc : c.Fits n)
    (hr : Domain s z t) (v : List (ℕ × ℕ)) {A B : ℝ}
    (ha : cash (budget s m (xs L)) ≤ A) (hb : cash (budget s m (ws L)) ≤ B) :
    Control z (rate v t) A B (centre n z t (Compact.expand (raw (complete c v L)))) := by
  rw [raw_complete,expand_input]
  obtain ⟨h₀,_,h₁⟩ := h.actual hs hc hr.pos t
  have hx := (budget_bound hr m n (xs L)).trans ha
  have hw := (budget_bound hr m n (ws L)).trans hb
  rw [h₀] at hx
  rw [h₁] at hw
  have hp := centre_profile hr.pos n (Compact.expand (raw L)) t
  refine ⟨centre_iso hr.pos t n _,?_⟩
  intro i j hj
  rw [extra n hr.pos]
  refine ⟨?_,(hp.2.2 i j hj).le.trans hw⟩
  have h₂ := hp.2.1 i
  rw [total_split j,total_split (ex n) (hit 0 _),hp.2.2 i j hj] at h₂
  exact (add_right_cancel h₂).le.trans hx

theorem side_reprice {p r : Cell} (h : AtSide c p r V) :
    AtSide c p r (reprice V) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

theorem span_reprice (h : Spans c V) : Spans c (reprice V) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

end Bilayer.Triplet.Cluster.Diagram.Overlap
