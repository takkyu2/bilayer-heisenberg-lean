module

public import Bilayer.Signal.Inner
public import Bilayer.Sweep.Values
public import Bilayer.Sweep.Refined
public import Bilayer.Signal.W205
public import Bilayer.Signal.W208
public import Bilayer.Signal.W215
public import Bilayer.Signal.W225
public import Bilayer.Signal.W250
public import Bilayer.Signal.W300
public import Bilayer.Signal.W1500
public import Bilayer.Signal.W1535
public import Bilayer.Signal.W1550

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Whole intervals in the physical coupling -/

set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

theorem interval205 {ω : State} (hl : 205/1000 ≤ g) (hr : g ≤ 208/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W205.witness W208.witness 205 208 65627091 9511543 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W205.holds W208.holds Sweep.verified190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem interval208 {ω : State} (hl : 208/1000 ≤ g) (hr : g ≤ 215/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W208.witness W215.witness 208 215 65569866 9787107 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W208.holds W215.holds Sweep.verified225 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem interval215 {ω : State} (hl : 215/1000 ≤ g) (hr : g ≤ 225/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W215.witness W225.witness 215 225 65569866 9787107 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W215.holds W225.holds Sweep.verified225 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem interval225 {ω : State} (hl : 225/1000 ≤ g) (hr : g ≤ 250/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W225.witness W250.witness 225 250 65569866 9787107 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W225.holds W250.holds Sweep.verified225 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem interval250 {ω : State} (hl : 250/1000 ≤ g) (hr : g ≤ 300/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W250.witness W300.witness 250 300 65461751 10215248 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W250.holds W300.holds Sweep.verified280 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem interval1500 {ω : State} (hl : 1500/1000 ≤ g) (hr : g ≤ 1535/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W1500.witness W1535.witness 1500 1535 57234277 19504758 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W1500.holds W1535.holds Sweep.verified1510 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem interval1535 {ω : State} (hl : 1535/1000 ≤ g) (hr : g ≤ 1550/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W1535.witness W1550.witness 1535 1550 56792143 19793710 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W1535.holds W1550.holds Sweep.verified1550 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

variable {ω : State}

theorem quarter (hl : 1/4 ≤ g) (hr : g ≤ 3/2) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (300/1000) with hh|hh
  · exact interval250 (by linarith) hh hω
  exact inner_band (by linarith) hr hω

theorem middle_band (hl : 9/40 ≤ g) (hr : g ≤ 307/200) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (250/1000) with hh|hh
  · exact interval225 (by linarith) hh hω
  rcases le_total g (1500/1000) with he|he
  · exact le_trans (by norm_num : (1:ℝ)/2500 ≤ 1/1000)
      (quarter (by linarith) (by linarith) hω)
  exact interval1500 he (by linarith) hω

theorem outer_band (hl : 41/200 ≤ g) (hr : g ≤ 31/20) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (208/1000) with hh|hh
  · exact interval205 (by linarith) hh hω
  rcases le_total g (215/1000) with he|he
  · exact interval208 hh he hω
  rcases le_total g (225/1000) with hx|hx
  · exact interval215 he hx hω
  rcases le_total g (1535/1000) with hy|hy
  · exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2500)
      (middle_band (by linarith) (by linarith) hω)
  exact interval1535 hy (by linarith) hω

theorem band_ordered (hl : 41/200 ≤ g) (hr : g ≤ 31/20) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (outer_band hl hr h)⟩

end Bilayer.Signal
