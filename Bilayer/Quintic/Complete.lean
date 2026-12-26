module

public import Bilayer.Quintic.Weak
public import Bilayer.Quintic.Edge
public import Bilayer.Quintic.Center
public import Bilayer.Signal.Further

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}

variable {ω : State}

/-! # Join the fourth moment near each endpoint to the third moment in the interior -/

theorem inner_band (hl : 134/1000 ≤ g) (hr : g ≤ 1636/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (140/1000) with h|h
  · exact band134 hl h hω
  rcases le_total g (158/1000) with h'|h'
  · exact band140 h h' hω
  rcases le_total g (1581/1000) with h|h
  · exact Further.inner_band (by linarith) h hω
  exact band1581 h hr hω

theorem middle_band (hl : 125/1000 ≤ g) (hr : g ≤ 1656/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (127/1000) with h|h
  · exact band125 hl h hω
  rcases le_total g (134/1000) with h'|h'
  · exact band127 h h' hω
  rcases le_total g (1636/1000) with h|h
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (inner_band h' h hω)
  exact band1636 h hr hω

theorem outer_band (hl : 121/1000 ≤ g) (hr : g ≤ 1667/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (125/1000) with h|h
  · exact band121 hl h hω
  rcases le_total g (1656/1000) with h'|h'
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (middle_band h h' hω)
  exact band1656 h' hr hω

theorem band_ordered (hl : 121/1000 ≤ g) (hr : g ≤ 1667/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Quintic
