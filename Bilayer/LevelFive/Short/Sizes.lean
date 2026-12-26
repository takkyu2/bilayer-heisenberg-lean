module

public import Bilayer.LevelFive.Short.Unit
public import Bilayer.Blend.Compatible

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Pocket
open Function Translation Diagram.Compact Weighted Overlap

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sizes : Blend.Priced units 6 (xs added.tail) 31991127437 ∧
    Blend.Priced units 6 (ws added) 4639455140 := by
  constructor <;> refine ⟨by decide +kernel,?_⟩
  all_goals intro j hj; interval_cases j <;> decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Pocket
