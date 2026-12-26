module

public import Bilayer.Angular.Complete
public import Bilayer.Reach.Low
public import Bilayer.Reach.High

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

theorem inner_band (hl : 92/1000 ≤ g) (hr : g ≤ 1661/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (93/1000) with h1|h1
  · exact band92 hl h1 hω
  rcases le_total g (94/1000) with h2|h2
  · exact band93 h1 h2 hω
  rcases le_total g (96/1000) with h3|h3
  · exact band94 h2 h3 hω
  rcases le_total g (98/1000) with h4|h4
  · exact band96 h3 h4 hω
  rcases le_total g (1655/1000) with h5|h5
  · exact Angular.inner_band h4 h5 hω
  rcases le_total g (1660/1000) with h6|h6
  · exact band1655 h5 h6 hω
  exact band1660 h6 hr hω

theorem middle_band (hl : 85/1000 ≤ g) (hr : g ≤ 1680/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (86/1000) with h1|h1
  · exact band85 hl h1 hω
  rcases le_total g (88/1000) with h2|h2
  · exact band86 h1 h2 hω
  rcases le_total g (90/1000) with h3|h3
  · exact band88 h2 h3 hω
  rcases le_total g (92/1000) with h4|h4
  · exact band90 h3 h4 hω
  rcases le_total g (1661/1000) with h5|h5
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (inner_band h4 h5 hω)
  rcases le_total g (1662/1000) with h6|h6
  · exact band1661 h5 h6 hω
  rcases le_total g (1668/1000) with h7|h7
  · exact band1662 h6 h7 hω
  rcases le_total g (1675/1000) with h8|h8
  · exact band1668 h7 h8 hω
  exact band1675 h8 hr hω

theorem outer_band (hl : 81/1000 ≤ g) (hr : g ≤ 1692/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (82/1000) with h1|h1
  · exact band81 hl h1 hω
  rcases le_total g (83/1000) with h2|h2
  · exact band82 h1 h2 hω
  rcases le_total g (85/1000) with h3|h3
  · exact band83 h2 h3 hω
  rcases le_total g (1680/1000) with h4|h4
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (middle_band h3 h4 hω)
  rcases le_total g (1682/1000) with h5|h5
  · exact band1680 h4 h5 hω
  rcases le_total g (1688/1000) with h6|h6
  · exact band1682 h5 h6 hω
  exact band1688 h6 hr hω

theorem band_ordered (hl : 81/1000 ≤ g) (hr : g ≤ 1692/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Reach
