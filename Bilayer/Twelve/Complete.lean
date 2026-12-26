module

public import Bilayer.Twelve.Low
public import Bilayer.Twelve.High

@[expose] public section
noncomputable section

namespace Bilayer.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

theorem inner_band (hl : 33/1000 ≤ g) (hr : g ≤ 1766/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (38/1000) with h1|h1
  · exact block33 hl h1 hω
  rcases le_total g (51/1000) with h2|h2
  · exact block38 h1 h2 hω
  rcases le_total g (1661/1000) with h3|h3
  · exact Field.inner_band h2 h3 hω
  exact block1661 h3 hr hω

theorem middle_band (hl : 29/1000 ≤ g) (hr : g ≤ 1786/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (33/1000) with h1|h1
  · exact block29 hl h1 hω
  rcases le_total g (1766/1000) with h2|h2
  · exact le_trans (by norm_num) (inner_band h1 h2 hω)
  exact block1766 h2 hr hω

theorem outer_band (hl : 25/1000 ≤ g) (hr : g ≤ 1800/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (26/1000) with h0|h0
  · exact block25 hl h0 hω
  rcases le_total g (27/1000) with h1|h1
  · exact le_trans (by norm_num) (block26 h0 h1 hω)
  rcases le_total g (29/1000) with h2|h2
  · exact le_trans (by norm_num) (block27 h1 h2 hω)
  rcases le_total g (1786/1000) with h3|h3
  · exact le_trans (by norm_num) (middle_band h2 h3 hω)
  rcases le_total g (1798/1000) with h4|h4
  · exact block1786 h3 h4 hω
  exact block1798 h4 hr hω

theorem band_ordered (hl : 25/1000 ≤ g) (hr : g ≤ 1800/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Twelve
