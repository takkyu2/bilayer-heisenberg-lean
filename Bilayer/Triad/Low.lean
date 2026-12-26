module

public import Bilayer.Quintic.Sector
public import Bilayer.Twelve.Low

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

theorem field_line (hg : 0 ≤ g) :
    ∀ᶠ l : ℕ in atTop, ∀ u : Wave (box l g), Ground (box l g) u →
      ((66877850:ℕ):ℝ)/10^8 + g*(((5754500:ℕ):ℝ)/10^8) < binding u := by
  filter_upwards [Field.lower hg] with n h
  intro u hu
  apply lt_of_eq_of_lt _ (h u hu)
  unfold Field.base
  push_cast
  ring

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem section281 (hl : 281/10000 ≤ g) (hr : g ≤ 29/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.fitsSector true 11 9 Twelve.FlatW27.witness Twelve.FlatW29.witness
      27 29 66877850 5754500 40000 := by
    unfold Quintic.fitsSector Quintic.coneTest Quintic.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) Twelve.FlatW27.holds Twelve.FlatW29.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem section324 (hl : 324/10000 ≤ g) (hr : g ≤ 33/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.fitsSector true 17 3 Twelve.FlatW29.witness Twelve.FlatW33.witness
      29 33 66877850 5754500 100000 := by
    unfold Quintic.fitsSector Quintic.coneTest Quintic.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.sector_interval (e:=66877850) (t:=5754500)
    (fun hg => field_line hg) Twelve.FlatW29.holds Twelve.FlatW33.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

end Bilayer.Triad
