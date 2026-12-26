module

public import Bilayer.Stamp.Factory

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Slices
variable {n j m k : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
  {L : Records} {F : ℕ → Rows} {v : List (ℕ × ℕ)}

theorem both_channels (h : Ready c L) (hs : limited c) (hc : c.Fits n) (hz : 0 < z)
    (t : ℝ) (v : List (ℕ × ℕ)) (hf : LocalMatch k F (kernelPlan m L)) :
    let C := centre n z t (Compact.expand (raw L))
    readAt (plot n) z t (forward v m k F L) = Marker.invoice z (rate v t) 0 (ex n) C ∧
    readAt (plot n) z t (backward v m k F L) = Marker.invoice z (rate v t) (ex n) 0 C := by
  obtain ⟨ha,hb,hw⟩ := h.ends
  have hx := side_reprice (side_bands ha m)
  have hy := side_reprice (side_bands hb m)
  have ax : ∀ a ∈ fresh m (xs L), usable c (table a.rows) := fun a h => (hx a h).1
  have ay : ∀ a ∈ fresh m (ys L), usable c (table a.rows) := fun a h => (hy a h).1
  have hf' := fresh_match hf
  have h₁ := eval_loss hc hz t hx hy (span_reprice (span_bands hw m))
  obtain ⟨ha',hb',hw'⟩ := h.actual hs hc hz t
  have e₁ := stencil_eq hc hz t (right_visible hc) (Or.inl ⟨rfl,rfl⟩ : Ordered origin right) v ax ay
  have e₂ := stencil_eq hc hz t (left_visible hc) (Or.inr ⟨rfl,rfl⟩ : Ordered right origin) v ay ax
  dsimp only
  rw [forward,backward,channel,channel]
  simp only [show Nat.beq origin origin = true by decide,show Nat.beq right origin = false by decide,
    Bool.false_eq_true,↓reduceIte,e₁,e₂,origin_at,right_at,eval_tracePlan hf',
    Marker.invoice_eq]
  simp only [fresh,h₁,reprice_eval,eval_bands,ha',hb',hw']
  rw [hit_comm 0 (ex n),mul_comm (away 0 (hit (ex n) _))]
  simp only [Diagram.trace,LinearMap.smul_apply,trace_swap (ex n) 0]
  simp
end Bilayer.Triplet.Cluster.Stamp
