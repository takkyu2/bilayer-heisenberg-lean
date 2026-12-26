module

public import Bilayer.Blend.Error
public import Bilayer.Seventh.Tables.Wide7Unit
public import Bilayer.Seventh.Tables.Wide7Data6
public import Bilayer.Seventh.Tables.Wide7Data7
public import Bilayer.Slices.Wide6Sums

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Wide7
open Function Translation Compact Weighted

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false


open Overlap Blend

def coefficients : ℕ → Rows
  | 0 => Wide6.data0
  | 1 => Wide6.data1
  | 2 => Wide6.data2
  | 3 => Wide6.data3
  | 4 => Wide6.data4
  | 5 => Wide6.data5
  | 6 => data6
  | 7 => data7
  | _ => []

def paidAt (j : ℕ) := grouped (Stamp.reduced units) j (combineRows units coefficients j)

theorem early (j : ℕ) (hj : j ≤ 5) : paidAt j ≤ bill := by
  interval_cases j <;> decide +kernel

end Bilayer.Triplet.Cluster.Diagram.Slices.Wide7
