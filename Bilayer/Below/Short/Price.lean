module

public import Bilayer.Below.Short.Unit
public import Bilayer.Contour.Short.Price
public import Bilayer.Slices.Small6Sums
public import Bilayer.Blend.Error

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
open Function Translation Diagram.Compact Weighted Overlap

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

open Blend

theorem priced (j : ℕ) (hj : j ≤ 6) :
    Loops.amount (Stamp.reduced units) j (combineRows units Small6.Short.coefficients j) ≤ allowance := by
  interval_cases j <;> decide +kernel

theorem funded : Billed units Small6.Short.coefficients 6 allowance := by
  intro j hj n z t h
  rw [← Blend.combined h,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr h.denom)]
  exact (Loops.amount_le (Stamp.reduced_domain h) _ _).trans (cash_mono (priced _ hj))

end Bilayer.Triplet.Cluster.Diagram.Slices.Small6.InnerFour
