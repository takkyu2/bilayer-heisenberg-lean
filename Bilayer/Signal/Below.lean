module

public import Bilayer.Signal.Long
public import Bilayer.Range.Energy190
public import Bilayer.Signal.W138
public import Bilayer.Signal.W140
public import Bilayer.Signal.W144
public import Bilayer.Signal.W146
public import Bilayer.Signal.W158
public import Bilayer.Signal.W183
public import Bilayer.Signal.W212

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

theorem extra_138 {ω : State} (hl : 138/1000 ≤ g) (hr : g ≤ 140/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W138.witness W140.witness 138 140 66081235 9237784 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W138.holds W140.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_140 {ω : State} (hl : 140/1000 ≤ g) (hr : g ≤ 144/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W140.witness W144.witness 140 144 66081235 9237784 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W140.holds W144.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_144 {ω : State} (hl : 144/1000 ≤ g) (hr : g ≤ 146/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W144.witness W146.witness 144 146 66081235 9237784 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W144.holds W146.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_146 {ω : State} (hl : 146/1000 ≤ g) (hr : g ≤ 158/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W146.witness W158.witness 146 158 66081235 9237784 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W146.holds W158.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_158 {ω : State} (hl : 158/1000 ≤ g) (hr : g ≤ 183/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W158.witness W183.witness 158 183 66081235 9237784 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W158.holds W183.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem extra_183 {ω : State} (hl : 183/1000 ≤ g) (hr : g ≤ 212/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W183.witness W212.witness 183 212 66081235 9237784 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W183.holds W212.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Signal
