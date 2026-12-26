module

public import Bilayer.Stamp.Match
public import Bilayer.Stamp.Iso

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


open Slices
variable {n j m k : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
  {L : Records} {F : ℕ → Rows} {v : List (ℕ × ℕ)}

def channel (p r : ℕ) (v : List (ℕ × ℕ)) (k : ℕ) (F : ℕ → Rows) (X Y Z : Plan) :=
  let H := tracePlan k F (rawLoss X Y Z)
  if Nat.beq p origin then stencil p r v X Y Z H else stencil p r v Y X Z H

def forward (v : List (ℕ × ℕ)) (m k : ℕ) (F : ℕ → Rows) (L : Records) :=
  channel origin right v k F (fresh m (xs L)) (fresh m (ys L)) (fresh m (ws L))

def backward (v : List (ℕ × ℕ)) (m k : ℕ) (F : ℕ → Rows) (L : Records) :=
  channel right origin v k F (fresh m (xs L)) (fresh m (ys L)) (fresh m (ws L))

theorem fresh_match (hf : LocalMatch k F (kernelPlan m L)) :
    LocalMatch k F (rawLoss (fresh m (xs L)) (fresh m (ys L)) (fresh m (ws L))) := by
  have he := Same.loss (same_reprice (bands m (xs L))) (same_reprice (bands m (ys L)))
      (same_reprice (bands m (ws L)))
  intro j hj u w
  unfold fresh
  rw [he.rows]
  exact hf j hj u w

theorem paid_channels (h : Ready c L) (hc : c.Fits n) (hr : Domain s z t)
    (v : List (ℕ × ℕ)) (m k : ℕ) (F : ℕ → Rows) :
    ValidAt s (plot n) z t (forward v m k F L) ∧
    ValidAt s (plot n) z t (backward v m k F L) := by
  obtain ⟨ha,hb,_⟩ := h.ends
  have hx := side_reprice (side_bands ha m)
  have hy := side_reprice (side_bands hb m)
  have ax : ∀ a ∈ fresh m (xs L), usable c (table a.rows) := fun a h => (hx a h).1
  have ay : ∀ a ∈ fresh m (ys L), usable c (table a.rows) := fun a h => (hy a h).1
  have px : Paid s n z t (fresh m (xs L)) := paid_reprice hr _ _
  have py : Paid s n z t (fresh m (ys L)) := paid_reprice hr _ _
  have pz : Paid s n z t (fresh m (ws L)) := paid_reprice hr _ _
  have ph := paid_tracePlan hr ((paid_cutZ hr n (fresh m (ws L))).append
    (paid_matched hc hr hx hy px py).1) k F
  exact ⟨stencil_valid hc hr (right_visible hc) origin v ax ay px py pz ph,
    stencil_valid hc hr (left_visible hc) right v ay ax py px pz ph⟩
end Bilayer.Triplet.Cluster.Stamp
