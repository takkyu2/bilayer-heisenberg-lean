module

public import Bilayer.Signal.Near
public import Bilayer.Signal.Beyond
public import Bilayer.Signal.Broad

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Consequences of the two extended trial states -/

namespace Extended
variable {ω : State}

theorem inner_band (hl : 211/1000 ≤ g) (hr : g ≤ 391/250) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (215/1000) with h|h
  · exact long_211 hl h hω
  rcases le_total g (225/1000) with h'|h'
  · exact long_215 h h' hω
  rcases le_total g (250/1000) with h|h
  · exact long_225 h' h hω
  rcases le_total g (1500/1000) with h'|h'
  · exact quarter (by linarith) (by linarith) hω
  rcases le_total g (1535/1000) with h|h
  · exact long_1500 h' h hω
  rcases le_total g (1550/1000) with h'|h'
  · exact long_1535 h h' hω
  exact long_1550 h' (by linarith) hω

theorem middle_band (hl : 197/1000 ≤ g) (hr : g ≤ 1591/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (205/1000) with h|h
  · exact long_197 hl h hω
  rcases le_total g (211/1000) with h'|h'
  · exact long_205 h h' hω
  rcases le_total g (1564/1000) with h|h
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000) (inner_band h' (by linarith) hω)
  rcases le_total g (1580/1000) with h'|h'
  · exact long_1564 h h' hω
  exact long_1580 h' hr hω

theorem outer_band (hl : 93/500 ≤ g) (hr : g ≤ 1607/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (187/1000) with h|h
  · exact long_186 (by linarith) h hω
  rcases le_total g (190/1000) with h'|h'
  · exact long_187 h h' hω
  rcases le_total g (197/1000) with h|h
  · exact long_190 h' h hω
  rcases le_total g (1591/1000) with h'|h'
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500) (middle_band h h' hω)
  exact long_1591 h' hr hω

theorem band_ordered (hl : 93/500 ≤ g) (hr : g ≤ 1607/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Extended
end Bilayer.Signal
