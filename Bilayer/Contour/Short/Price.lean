module

public import Bilayer.Contour.Short.Unit
public import Bilayer.Loops.Sum
public import Bilayer.Slices.Small6Sums
public import Bilayer.Blend.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Short
open Function Translation Compact Weighted Overlap

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

open Blend

def coefficients : ℕ → Rows
  | 0 => data0
  | 1 => data1
  | 2 => data2
  | 3 => data3
  | 4 => data4
  | 5 => data5
  | 6 => data6
  | _ => []

theorem steps : ∀ j ≤ 6, Represents chart (panels stock result j) (coefficients j) := by
  intro j hj
  interval_cases j
  · exact rep0
  · exact rep1
  · exact rep2
  · exact rep3
  · exact rep4
  · exact rep5
  · exact rep6

theorem priced (j : ℕ) (hj : j ≤ 6) :
    Loops.amount (Stamp.reduced units) j (combineRows units coefficients j) ≤ allowance := by
  interval_cases j <;> decide +kernel

theorem funded : Billed units coefficients 6 allowance := by
  intro j hj n z t h
  rw [← Blend.combined h,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr h.denom)]
  exact (Loops.amount_le (Stamp.reduced_domain h) _ _).trans (cash_mono (priced _ hj))

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.Short
