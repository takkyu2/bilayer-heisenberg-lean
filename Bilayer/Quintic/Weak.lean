module

public import Bilayer.Quintic.Interval
public import Bilayer.Range.Energy190
public import Bilayer.Quintic.W121
public import Bilayer.Quintic.W125
public import Bilayer.Quintic.W127
public import Bilayer.Quintic.W134

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel
open Signal

variable {g : ℝ}

/-! # Intervals towards the uncoupled planes -/

set_option maxRecDepth 40000
set_option maxHeartbeats 48000000

theorem band121 {ω : State} (hl : 121/1000 ≤ g) (hr : g ≤ 125/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Quintic.fitsPair W121.witness W125.witness 121 125 66081235 9237784 5000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W121.holds W125.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band125 {ω : State} (hl : 125/1000 ≤ g) (hr : g ≤ 127/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W125.witness W127.witness 125 127 66081235 9237784 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W125.holds W127.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem band127 {ω : State} (hl : 127/1000 ≤ g) (hr : g ≤ 134/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Quintic.fitsPair W127.witness W134.witness 127 134 66081235 9237784 40000 := by
    unfold Quintic.fitsPair Quintic.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.long_interval W127.holds W134.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Quintic
