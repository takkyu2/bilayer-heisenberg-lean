module

public import Bilayer.Triad.High
public import Bilayer.Triad.Low

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

theorem inner_band (hl : 324/10000 ≤ g) (hr : g ≤ 1766/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (33/1000) with h|h
  · exact section324 hl h hω
  exact Twelve.inner_band h hr hω

theorem middle_band (hl : 281/10000 ≤ g) (hr : g ≤ 1821/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (29/1000) with hu|hu
  · exact section281 hl hu hω
  rcases le_total g (1800/1000) with h|h
  · exact Flips.middle_band hu h hω
  rcases le_total g (1801/1000) with h₁|h₁
  · exact block1800 h h₁ hω
  rcases le_total g (1814/1000) with h₂|h₂
  · exact le_trans (by norm_num) (block1801 h₁ h₂ hω)
  exact block1814 h₂ hr hω

theorem outer_band (hl : 24/1000 ≤ g) (hr : g ≤ 1830/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (1800/1000) with h|h
  · exact Flips.outer_band hl (by linarith) hω
  rcases le_total g (1821/1000) with h₁|h₁
  · exact le_trans (by norm_num) (middle_band (by linarith) h₁ hω)
  exact le_trans (by norm_num) (block1821 h₁ hr hω)

theorem band_ordered (hl : 24/1000 ≤ g) (hr : g ≤ 1830/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Triad
