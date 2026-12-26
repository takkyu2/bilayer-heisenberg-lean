module

public import Bilayer.Weighted.Source

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

variable {L : Records} {k : ℕ} {F : ℕ → Rows}

/-! # Exact evaluation of the proposed anchored lists -/

theorem sides_paid (hr : Domain s z t) (n : ℕ) (f : Record → Rows) (L : Records) :
    Paid s n z t (takePlan f L) := by
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  exact item_paid hr _ _ _

theorem Ready.actual (h : Ready c L) (hs : limited c) (hc : c.Fits n)
    (hz : 0 < z) (t : ℝ) :
    let C := centre n z t (Compact.expand (raw L))
    interpret n z t (xs L) = away (ex n) (hit 0 C) ∧
    interpret n z t (ys L) = away 0 (hit (ex n) C) ∧
    interpret n z t (ws L) = hit (ex n) (hit 0 C) := by
  obtain ⟨h₀,h₁,ha,hb,hw⟩ := h.offsets
  dsimp only
  rw [← ha,← hb,← hw,← calc_eq sampleRate,← calc_eq sampleRate n z t (priceRows (yP _ _ _)),
    ← calc_eq sampleRate n z t (priceRows (zP _ _ _)),calc_cost,calc_cost,calc_cost]
  exact ⟨x_eq hs hc hz h₀ 1 t,y_eq hs hc hz h₁ 1 t,z_eq hs hc hz h₀ 1 t⟩

def sourceLoss (L : Records) := rawLoss (xs L) (ys L) (ws L)

def applied (k : ℕ) (F : ℕ → Rows) (L : Records) := columnPlan k F (xs L) (ys L) (ws L)

theorem Ready.computed (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hr : Domain s z t)
    (hf : LocalMatch k F (sourceLoss L)) :
    Valid n z t (runPlan s (applied k F L)) ∧
    copies n (calcSum n z t (runPlan s (applied k F L))) =
      (2:ℂ) • vacuumColumn z (centre n z t (Compact.expand (raw L))) := by
  obtain ⟨ha,hb,hw⟩ := h.ends
  refine ⟨paid_iff.mp (paid_column hc hr ha hb hw (sides_paid hr _ _ _)
    (sides_paid hr _ _ _) (sides_paid hr _ _ _) k F),?_⟩
  obtain ⟨hx,hy,hz⟩ := h.actual hs hc hr.pos t
  rw [calc_eq,applied,calc_column hc hr.pos t ha hb hw hf,
    ← formula hr.pos (east_ne n) hx hy hz,map_smul,
    vacuum_eq z (show Invariant (centre n z t (Compact.expand (raw L))) from invariant_copies _)]

def sumPlan (s : Units) (V : Plan) := (V.map fun a => a.price s).sum

theorem fee_eq' (s : Units) (V : Plan) : billSum (runPlan s V) = sumPlan s V := by
  simp only [billSum,runPlan,Compact.expand,realize,List.map_map,comp_def,sumPlan]
  rfl

theorem Paid.sum_bound (h : Paid s n z t V) :
    total (interpret n z t V) ≤ cash (sumPlan s V) := by
  rw [← calc_eq s,← fee_eq']
  exact (paid_iff.mp h).total_le

theorem Ready.profile (h : Ready c L) (hs : limited c) (hc : c.Fits n)
    (hr : Domain s z t) (v : List (ℕ × ℕ)) {A B : ℝ}
    (ha : cash (sumPlan s (xs L)) ≤ A) (hb : cash (sumPlan s (ws L)) ≤ B) :
    Control z (rate v t) A B (centre n z t (Compact.expand (raw (complete c v L)))) := by
  rw [raw_complete,expand_input]
  obtain ⟨h₀,_,h₁⟩ := h.actual hs hc hr.pos t
  have hx := (sides_paid hr n Record.x L).sum_bound.trans ha
  have hw := (sides_paid hr n Record.w L).sum_bound.trans hb
  rw [← xs,h₀] at hx
  rw [← ws,h₁] at hw
  have hp := centre_profile hr.pos n (Compact.expand (raw L)) t
  refine ⟨centre_iso hr.pos t n _,?_⟩
  intro i j hj
  rw [extra n hr.pos]
  refine ⟨?_,(hp.2.2 i j hj).le.trans hw⟩
  have h₂ := hp.2.1 i
  rw [total_split j,total_split (ex n) (hit 0 _),hp.2.2 i j hj] at h₂
  exact (add_right_cancel h₂).le.trans hx

end Bilayer.Triplet.Cluster.Diagram.Weighted
