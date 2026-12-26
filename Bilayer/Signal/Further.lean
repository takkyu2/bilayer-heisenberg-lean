module

public import Bilayer.Signal.Below
public import Bilayer.Signal.Above
public import Bilayer.Signal.Advance

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Whole intervals from the third moment on both layers -/

namespace Further
variable {ω : State}

theorem inner_band (hl : 79/500 ≤ g) (hr : g ≤ 1581/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (183/1000) with h|h
  · exact extra_158 (by linarith) h hω
  rcases le_total g (212/1000) with h'|h'
  · exact extra_183 h h' hω
  rcases le_total g (1562/1000) with h|h
  · exact Extended.inner_band (by linarith) (by linarith) hω
  exact extra_1562 h hr hω

theorem middle_band (hl : 18/125 ≤ g) (hr : g ≤ 1603/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (146/1000) with h|h
  · exact extra_144 (by linarith) h hω
  rcases le_total g (158/1000) with h'|h'
  · exact extra_146 h h' hω
  rcases le_total g (1581/1000) with h|h
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (inner_band (by linarith) h hω)
  exact extra_1581 h hr hω

theorem outer_band (hl : 69/500 ≤ g) (hr : g ≤ 809/500) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (140/1000) with h|h
  · exact extra_138 (by linarith) h hω
  rcases le_total g (144/1000) with h'|h'
  · exact extra_140 h h' hω
  rcases le_total g (1603/1000) with h|h
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (middle_band (by linarith) h hω)
  rcases le_total g (1616/1000) with h'|h'
  · exact extra_1603 h h' hω
  exact extra_1616 h' (by linarith) hω

theorem band_ordered (hl : 69/500 ≤ g) (hr : g ≤ 809/500) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Further
end Bilayer.Signal
