module

public import Bilayer.Cert.Blocks.Core
public import Bilayer.Cert.Blocks.West
public import Bilayer.Cert.Blocks.East

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation

variable {n : ℕ} {g : ℝ}


open Cert

/-! # Unconditional bulk bounds from the five-neighbour constraint -/

variable {ω : State}
theorem inner_band (hl : 83/200 ≤ g) (hr : g ≤ 61/50) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (440/1000) with h0|h0
  · exact B415.band (by linarith only [hl]) h0 hω
  rcases le_total g (480/1000) with h1|h1
  · exact B440.band h0 h1 hω
  rcases le_total g (650/1000) with h2|h2
  · exact B480.band h1 h2 hω
  rcases le_total g (880/1000) with h3|h3
  · exact B650.band h2 h3 hω
  rcases le_total g (1090/1000) with h4|h4
  · exact B880.band h3 h4 hω
  rcases le_total g (1170/1000) with h5|h5
  · exact B1090.band h4 h5 hω
  rcases le_total g (1200/1000) with h6|h6
  · exact B1170.band h5 h6 hω
  rcases le_total g (1215/1000) with h7|h7
  · exact B1200.band h6 h7 hω
  exact B1215.band h7 (by linarith only [hr]) hω

theorem middle_band (hl : 77/200 ≤ g) (hr : g ≤ 63/50) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (400/1000) with h0|h0
  · exact B385.band (by linarith only [hl]) h0 hω
  rcases le_total g (415/1000) with h1|h1
  · exact B400.band h0 h1 hω
  rcases le_total g (1220/1000) with h2|h2
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000)
      (inner_band (by linarith) (by linarith) hω)
  rcases le_total g (1250/1000) with h3|h3
  · exact B1220.band h2 h3 hω
  exact B1250.band h3 (by linarith only [hr]) hω

theorem outer_band (hl : 46/125 ≤ g) (hr : g ≤ 161/125) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (370/1000) with h0|h0
  · exact B368.band (by linarith only [hl]) h0 hω
  rcases le_total g (385/1000) with h1|h1
  · exact B370.band h0 h1 hω
  rcases le_total g (1260/1000) with h2|h2
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500)
      (middle_band (by linarith) (by linarith) hω)
  rcases le_total g (1280/1000) with h3|h3
  · exact B1260.band h2 h3 hω
  rcases le_total g (1285/1000) with h4|h4
  · exact B1280.band h3 h4 hω
  exact B1285.band h4 (by linarith only [hr]) hω

theorem band_ordered (hl : 46/125 ≤ g) (hr : g ≤ 161/125) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Order
