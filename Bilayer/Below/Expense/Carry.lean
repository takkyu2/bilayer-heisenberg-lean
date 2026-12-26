module

public import Bilayer.Below.Extend
public import Bilayer.Below.Expense.Table
public import Bilayer.Below.Tables.Later9Data8
public import Bilayer.Below.Tables.Later9Data9
public import Bilayer.Seventh.Expense.Low

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Below
open Function Translation Diagram.Compact Weighted Blend Overlap

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false


def bill9 : ℕ := 278853380536

def coefficients9 (j : ℕ) : Rows :=
  if j = 9 then Later9.data9 else if j = 8 then Later9.data8 else Wide7.coefficients j

theorem old9 (j : ℕ) (hj : j ≤ 7) : coefficients9 j = Wide7.coefficients j := by
  simp [coefficients9,show j ≠ 8 by omega,show j ≠ 9 by omega]

theorem fee8 : longCost + grouped (Stamp.reduced units) 8
    (Loops.carry8 units Wide7.coefficients shortSix (coefficients9 8)) ≤ bill9 := by
  decide +kernel

theorem fee9 : longCost + grouped (Stamp.reduced units) 9
    (Loops.carry9 units Wide7.coefficients shortSix (coefficients9 8) (coefficients9 9)) ≤ bill9 := by
  decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Below
