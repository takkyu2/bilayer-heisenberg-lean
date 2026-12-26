module

public import Bilayer.Paths.Small

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner

/-! # Identifying the leading anchored contribution by its decoded batch -/

variable {n : ℕ} {c : Chart} {z t : ℝ} {e : Record} {L : Records} {s : Units}

def actualPaths (n : ℕ) (e : Record) :=
  e.deg = 2 ∧ e.w = [] ∧ ∀ z : ℝ, Diagram.read n z (table e.x) = (288:ℂ) • spokes z 0

theorem origin (hn : 0 < n) (hs : limited c) (hc : c.Fits n)
    (h : Ready c [e]) (hp : actualPaths n e) (hz : 0 < z) (t : ℝ) (j : Rung n) :
    hit j (centre n z t (Compact.expand (raw [e]))) =
      -packet z (1152*t^2) j (walks j) := by
  obtain ⟨hx,_,hw⟩ := h.actual hs hc hz t
  apply from_origin hz hn
  change hit 0 (centre n z t (Compact.expand (raw [e]))) = _
  rw [← split_hit (ex n) (hit 0 (centre n z t (Compact.expand (raw [e])))),← hx,← hw]
  simp only [xs,ws,takePlan,List.map_cons,List.map_nil,calc_cons',calc_empty,add_zero,
    item,Item.eval,value,hp.1,hp.2.1,hp.2.2,show table [] = [] by rfl,read_nil,smul_zero]

theorem split_extra (n : ℕ) (z t : ℝ) (e : Record) (L : Records) :
    centre n z t (Compact.expand (raw (e :: L))) =
    centre n z t (Compact.expand (raw [e])) + centre n z t (Compact.expand (raw L)) := by
  rw [show e :: L = [e] ++ L by rfl,raw,List.map_append,expand_append,centre,calc_append,map_add]
  rfl

end Bilayer.Triplet.Cluster.Paths
