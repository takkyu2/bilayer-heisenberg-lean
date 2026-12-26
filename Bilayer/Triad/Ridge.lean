module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Wider
public import Bilayer.Ladder.Data.RidgeLower
public import Bilayer.Triad.High.SlabW1840
public import Bilayer.Triad.High.SlabW1851
public import Bilayer.Triad.High.SlabW1856

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem section18398 (hl : 1831/1000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 44 1 SlabW1831.witness SlabW1840.witness
      1831 1840 52347142 23074212 40000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte, show (1:ℤ) ≠ 0 by decide]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=52347142) (t:=23074212)
    (fun hg => SquareBand.Input.Ridge.line hg) SlabW1831.holds SlabW1840.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block1840 (hl : 1840/1000 ≤ g) (hr : g ≤ 1851/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 SlabW1840.witness SlabW1851.witness
      1840 1851 52347142 23074212 5000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=52347142) (t:=23074212)
    (fun hg => SquareBand.Input.Ridge.line hg) SlabW1840.holds SlabW1851.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem section18524 (hl : 1851/1000 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 7 18 SlabW1851.witness SlabW1856.witness
      1851 1856 52347142 23074212 5000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte, show (18:ℤ) ≠ 0 by decide]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=52347142) (t:=23074212)
    (fun hg => SquareBand.Input.Ridge.line hg) SlabW1851.holds SlabW1856.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem ridge_middle (hl : 281/10000 ≤ g) (hr : g ≤ 18398/10000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (1831/1000) with h|h
  · exact wide_middle hl (by linarith) hω
  exact section18398 h hr hω

theorem ridge_outer (hl : 24/1000 ≤ g) (hr : g ≤ 18524/10000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (1840/1000) with h|h
  · exact wide_outer hl (by linarith) hω
  rcases le_total g (1851/1000) with hu|hu
  · exact block1840 h hu hω
  exact section18524 hu hr hω

theorem ridge_ordered (hl : 24/1000 ≤ g) (hr : g ≤ 18524/10000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (ridge_outer hl hr h)⟩

end Bilayer.Triad
