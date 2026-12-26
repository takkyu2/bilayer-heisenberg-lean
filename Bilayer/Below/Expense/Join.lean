module

public import Bilayer.Below.Expense.Align
public import Bilayer.Below.Expense.Carry
public import Bilayer.Below.Tables.Later9Sums
public import Bilayer.Seventh.Join

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Below
open Function Translation Diagram.Compact Weighted Blend Overlap

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false


theorem steps9 : ∀ j ≤ 9, Represents Wide7.chart
    (panels Wide7.stock Later9.result j) (coefficients9 j) := by
  intro j hj
  rcases le_or_gt j 7 with hl|hl
  · rw [old9 j hl]
    intro n hc hs z hz
    rw [Preserve.aligned_panels retain9 hl]
    exact Wide7.steps j hl hc hs hz
  interval_cases j
  · exact Later9.rep8
  · exact Later9.rep9

end Bilayer.Triplet.Cluster.Diagram.Slices.Below
