module

public import Bilayer.Station.Complete
public import Bilayer.Angular.Low
public import Bilayer.Angular.High

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

theorem inner_band (hl : 98/1000 ≤ g) (hr : g ≤ 1655/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (99/1000) with h1|h1
  · exact band98 hl h1 hω
  rcases le_total g (101/1000) with h2|h2
  · exact band99 h1 h2 hω
  rcases le_total g (106/1000) with h3|h3
  · exact band101 h2 h3 hω
  rcases le_total g (1653/1000) with h4|h4
  · exact Station.inner_band h3 h4 hω
  exact band1653 h4 hr hω

theorem middle_band (hl : 90/1000 ≤ g) (hr : g ≤ 1675/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (91/1000) with h1|h1
  · exact band90 hl h1 hω
  rcases le_total g (94/1000) with h2|h2
  · exact band91 h1 h2 hω
  rcases le_total g (98/1000) with h3|h3
  · exact band94 h2 h3 hω
  rcases le_total g (1655/1000) with h4|h4
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (inner_band h3 h4 hω)
  rcases le_total g (1666/1000) with h5|h5
  · exact band1655 h4 h5 hω
  exact band1666 h5 hr hω

theorem outer_band (hl : 85/1000 ≤ g) (hr : g ≤ 1688/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (86/1000) with h1|h1
  · exact band85 hl h1 hω
  rcases le_total g (87/1000) with h2|h2
  · exact band86 h1 h2 hω
  rcases le_total g (89/1000) with h3|h3
  · exact band87 h2 h3 hω
  rcases le_total g (90/1000) with h4|h4
  · exact band89 h3 h4 hω
  rcases le_total g (1675/1000) with h5|h5
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (middle_band h4 h5 hω)
  rcases le_total g (1681/1000) with h6|h6
  · exact band1675 h5 h6 hω
  exact band1681 h6 hr hω

theorem band_ordered (hl : 85/1000 ≤ g) (hr : g ≤ 1688/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Angular
