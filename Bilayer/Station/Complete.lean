module

public import Bilayer.Wide.Complete
public import Bilayer.Station.Low
public import Bilayer.Station.High

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Station
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

theorem inner_band (hl : 106/1000 ≤ g) (hr : g ≤ 1653/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (107/1000) with h1|h1
  · exact band106 hl h1 hω
  rcases le_total g (112/1000) with h2|h2
  · exact band107 h1 h2 hω
  rcases le_total g (1644/1000) with h3|h3
  · exact Wide.inner_band h2 h3 hω
  exact band1644 h3 hr hω

theorem middle_band (hl : 98/1000 ≤ g) (hr : g ≤ 1673/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (99/1000) with h1|h1
  · exact band98 hl h1 hω
  rcases le_total g (103/1000) with h2|h2
  · exact band99 h1 h2 hω
  rcases le_total g (106/1000) with h3|h3
  · exact band103 h2 h3 hω
  rcases le_total g (1653/1000) with h4|h4
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (inner_band h3 h4 hω)
  rcases le_total g (1664/1000) with h5|h5
  · exact band1653 h4 h5 hω
  exact band1664 h5 hr hω

theorem outer_band (hl : 94/1000 ≤ g) (hr : g ≤ 1686/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (95/1000) with h1|h1
  · exact band94 hl h1 hω
  rcases le_total g (98/1000) with h2|h2
  · exact band95 h1 h2 hω
  rcases le_total g (1673/1000) with h3|h3
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (middle_band h2 h3 hω)
  rcases le_total g (1680/1000) with h4|h4
  · exact band1673 h3 h4 hω
  exact band1680 h4 hr hω

theorem band_ordered (hl : 94/1000 ≤ g) (hr : g ≤ 1686/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Station
