module

public import Bilayer.Reach.Complete
public import Bilayer.Field.Low

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order Bilayer.Dynamic


variable {g : ℝ} {ω : State}

theorem inner_band (hl : 51/1000 ≤ g) (hr : g ≤ 1661/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (53/1000) with h1|h1
  · exact band51 hl h1 hω
  rcases le_total g (56/1000) with h2|h2
  · exact band53 h1 h2 hω
  rcases le_total g (60/1000) with h3|h3
  · exact band56 h2 h3 hω
  rcases le_total g (65/1000) with h4|h4
  · exact band60 h3 h4 hω
  rcases le_total g (71/1000) with h5|h5
  · exact band65 h4 h5 hω
  rcases le_total g (78/1000) with h6|h6
  · exact band71 h5 h6 hω
  rcases le_total g (85/1000) with h7|h7
  · exact band78 h6 h7 hω
  rcases le_total g (92/1000) with h8|h8
  · exact band85 h7 h8 hω
  exact Reach.inner_band (h8) hr hω

theorem middle_band (hl : 45/1000 ≤ g) (hr : g ≤ 1680/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (46/1000) with h1|h1
  · exact band45 hl h1 hω
  rcases le_total g (48/1000) with h2|h2
  · exact band46 h1 h2 hω
  rcases le_total g (50/1000) with h3|h3
  · exact band48 h2 h3 hω
  rcases le_total g (51/1000) with h4|h4
  · exact band50 h3 h4 hω
  rcases le_total g (53/1000) with h5|h5
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band51 h4 h5 hω)
  rcases le_total g (56/1000) with h6|h6
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band53 h5 h6 hω)
  rcases le_total g (60/1000) with h7|h7
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band56 h6 h7 hω)
  rcases le_total g (65/1000) with h8|h8
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band60 h7 h8 hω)
  rcases le_total g (71/1000) with h9|h9
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band65 h8 h9 hω)
  rcases le_total g (78/1000) with h10|h10
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band71 h9 h10 hω)
  rcases le_total g (85/1000) with h11|h11
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band78 h10 h11 hω)
  rcases le_total g (92/1000) with h12|h12
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (band85 h11 h12 hω)
  exact Reach.middle_band (by linarith) hr hω

theorem outer_band (hl : 43/1000 ≤ g) (hr : g ≤ 1692/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (44/1000) with h1|h1
  · exact band43 hl h1 hω
  rcases le_total g (45/1000) with h2|h2
  · exact band44 h1 h2 hω
  rcases le_total g (46/1000) with h3|h3
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (band45 h2 h3 hω)
  rcases le_total g (48/1000) with h4|h4
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (band46 h3 h4 hω)
  rcases le_total g (50/1000) with h5|h5
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (band48 h4 h5 hω)
  rcases le_total g (51/1000) with h6|h6
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (band50 h5 h6 hω)
  rcases le_total g (53/1000) with h7|h7
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band51 h6 h7 hω)
  rcases le_total g (56/1000) with h8|h8
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band53 h7 h8 hω)
  rcases le_total g (60/1000) with h9|h9
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band56 h8 h9 hω)
  rcases le_total g (65/1000) with h10|h10
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band60 h9 h10 hω)
  rcases le_total g (71/1000) with h11|h11
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band65 h10 h11 hω)
  rcases le_total g (78/1000) with h12|h12
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band71 h11 h12 hω)
  rcases le_total g (85/1000) with h13|h13
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band78 h12 h13 hω)
  rcases le_total g (92/1000) with h14|h14
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/1000) (band85 h13 h14 hω)
  exact Reach.outer_band (by linarith) hr hω

theorem band_ordered (hl : 43/1000 ≤ g) (hr : g ≤ 1692/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Field
