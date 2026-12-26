module

public import Bilayer.Signal.To1500
public import Bilayer.Order.Certified
public import Bilayer.Sweep.Values
public import Bilayer.Sweep.Refined
public import Bilayer.Signal.W300
public import Bilayer.Signal.W415
public import Bilayer.Signal.W1220
public import Bilayer.Signal.W1370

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

theorem interval300 {ω : State} (hl : 300/1000 ≤ g) (hr : g ≤ 415/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W300.witness W415.witness 300 415 65202444 11001054 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W300.holds W415.holds Sweep.verified380 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem interval1220 {ω : State} (hl : 1220/1000 ≤ g) (hr : g ≤ 1370/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W1220.witness W1370.witness 1220 1370 59566389 17832522 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.interval W1220.holds W1370.holds Sweep.verified1280 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem inner_band {ω : State} (hl : 3/10 ≤ g) (hr : g ≤ 3/2) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (415/1000) with hh|hh
  · exact interval300 (by linarith) hh hω
  rcases le_total g (1220/1000) with he|he
  · exact Order.inner_band (by linarith) (by linarith) hω
  rcases le_total g (1370/1000) with hx|hx
  · exact interval1220 he hx hω
  exact interval1370 hx (by linarith) hω

end Bilayer.Signal
