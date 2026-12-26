module

public import Bilayer.Signal.Long
public import Bilayer.Range.Energy190
public import Bilayer.Signal.W186
public import Bilayer.Signal.W187
public import Bilayer.Signal.W190
public import Bilayer.Signal.W197
public import Bilayer.Signal.W205
public import Bilayer.Signal.W211
public import Bilayer.Signal.W215
public import Bilayer.Signal.W225
public import Bilayer.Signal.W250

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

theorem long_186 {ω : State} (hl : 186/1000 ≤ g) (hr : g ≤ 187/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W186.witness W187.witness 186 187 66081235 9237784 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W186.holds W187.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_187 {ω : State} (hl : 187/1000 ≤ g) (hr : g ≤ 190/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W187.witness W190.witness 187 190 66081235 9237784 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W187.holds W190.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_190 {ω : State} (hl : 190/1000 ≤ g) (hr : g ≤ 197/1000)
    (hω : Bulk g ω) : 1/20000 ≤ bragg ω := by
  have h : Blend.fitsPair W190.witness W197.witness 190 197 66081235 9237784 5000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W190.holds W197.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_197 {ω : State} (hl : 197/1000 ≤ g) (hr : g ≤ 205/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W197.witness W205.witness 197 205 66081235 9237784 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W197.holds W205.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_205 {ω : State} (hl : 205/1000 ≤ g) (hr : g ≤ 211/1000)
    (hω : Bulk g ω) : 1/2500 ≤ bragg ω := by
  have h : Blend.fitsPair W205.witness W211.witness 205 211 66081235 9237784 40000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W205.holds W211.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_211 {ω : State} (hl : 211/1000 ≤ g) (hr : g ≤ 215/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W211.witness W215.witness 211 215 66081235 9237784 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W211.holds W215.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_215 {ω : State} (hl : 215/1000 ≤ g) (hr : g ≤ 225/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W215.witness W225.witness 215 225 66081235 9237784 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W215.holds W225.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

theorem long_225 {ω : State} (hl : 225/1000 ≤ g) (hr : g ≤ 250/1000)
    (hω : Bulk g ω) : 1/1000 ≤ bragg ω := by
  have h : Blend.fitsPair W225.witness W250.witness 225 250 66081235 9237784 100000 := by
    unfold Blend.fitsPair Blend.test
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Blend.long_interval W225.holds W250.holds Range.proven190 h
    (g:=g) (by push_cast; exact hl) (by push_cast; exact hr) hω
  exact le_trans (by norm_num) hh

end Bilayer.Signal
