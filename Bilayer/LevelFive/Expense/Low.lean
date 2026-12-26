module

public import Bilayer.Seventh.Expense.Low
public import Bilayer.LevelFive.Expense.Table
public import Bilayer.Loops.Split

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
open Function Translation Compact Weighted

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

open Overlap Blend

def paidAt (j : ℕ) := grouped (Stamp.reduced units) j (combineRows units Wide7.coefficients j)

theorem early (j : ℕ) (hj : j ≤ 5) : paidAt j ≤ bill := by
  interval_cases j <;> decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.LevelFive
