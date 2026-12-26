module

public import Bilayer.Below.Alignment
public import Bilayer.Below.Tables.Later9Base

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Below
open Function Translation Diagram.Compact Weighted Overlap

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false


theorem degree9 : bounded 9 (raw Wide7.stock) = true := by
  have h := Wide7.degree_ok
  simp only [bounded,List.all_eq_true,Bool.and_eq_true,Nat.ble_eq] at h ⊢
  intro x hx
  have := h x hx
  omega

theorem retain9 : Preserve.Agree 7 Later9.result Wide7.result := by
  exact Preserve.aligned_retain (A:=Wide7.whole) (p:=Later9.mask) (q:=Wide7.mask)
    (by decide : 7 ≤ 9) (by decide +kernel)

end Bilayer.Triplet.Cluster.Diagram.Slices.Below
