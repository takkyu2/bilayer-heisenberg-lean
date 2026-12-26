module

public import Bilayer.Blend.Compatible
public import Bilayer.Seventh.Tables.Wide7Base

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Wide7.Discount
open Function Translation Compact Weighted

open Blend

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def units : Units := ⟨68,100,1,241⟩

theorem single_bound : Priced units 7 (xs added.tail) 35533492807 := by
  refine ⟨by decide +kernel,?_⟩
  intro j hj
  interval_cases j <;> decide +kernel

theorem joint_bound : Priced units 7 (ws added) 4456642049 := by
  refine ⟨by decide +kernel,?_⟩
  intro j hj
  interval_cases j <;> decide +kernel

theorem first : sumPlan units (xs [row0]) = 40462113260 := by decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Wide7.Discount
