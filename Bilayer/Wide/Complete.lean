module

public import Bilayer.Quintic.Complete
public import Bilayer.Wide.Weak
public import Bilayer.Wide.Edge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Wide
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

theorem inner_band (hl : 112/1000 ≤ g) (hr : g ≤ 1644/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (119/1000) with h|h
  · exact band112 hl h hω
  rcases le_total g (134/1000) with h'|h'
  · exact band119 h h' hω
  rcases le_total g (1636/1000) with h|h
  · exact Quintic.inner_band h' h hω
  exact band1636 h hr hω

theorem middle_band (hl : 104/1000 ≤ g) (hr : g ≤ 1664/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (105/1000) with h|h
  · exact band104 hl h hω
  rcases le_total g (112/1000) with h'|h'
  · exact band105 h h' hω
  rcases le_total g (1644/1000) with h|h
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (inner_band h' h hω)
  exact band1644 h hr hω

theorem outer_band (hl : 100/1000 ≤ g) (hr : g ≤ 1675/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (101/1000) with h|h
  · exact band100 hl h hω
  rcases le_total g (104/1000) with h'|h'
  · exact band101 h h' hω
  rcases le_total g (1664/1000) with h|h
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (middle_band h' h hω)
  exact band1664 h hr hω

theorem band_ordered (hl : 100/1000 ≤ g) (hr : g ≤ 1675/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Wide
