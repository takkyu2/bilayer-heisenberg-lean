module

public import Bilayer.LevelFive.Expense.Six
public import Bilayer.LevelFive.Expense.Seven

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Function Translation Diagram.Compact Weighted Blend Overlap

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem funded : Billed units Wide7.coefficients 7 bill := by
  intro j hj n z t h
  rcases le_or_gt j 5 with h'|h'
  · exact single_bound h (early j h')
  have hp := Loops.pair_bound (n:=n) h (C:=Wide7.coefficients) separated fee6 fee7
  interval_cases j
  · exact hp.1
  · exact hp.2

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
