module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Inner
public import Bilayer.Triad.High.SlabW1816
public import Bilayer.Triad.High.SlabW1822
public import Bilayer.Ladder.Data.RidgeLower

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem block1790 (hl : 1790/1000 ≤ g) (hr : g ≤ 1816/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 SlabW1790.witness SlabW1816.witness
      1790 1816 52347142 23074212 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=52347142) (t:=23074212)
    (fun hg => SquareBand.Input.Ridge.line hg) SlabW1790.holds SlabW1816.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem section18184 (hl : 1816/1000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 2 3 SlabW1816.witness SlabW1822.witness
      1816 1822 52347142 23074212 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte, show (3:ℤ) ≠ 0 by decide]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=52347142) (t:=23074212)
    (fun hg => SquareBand.Input.Ridge.line hg) SlabW1816.holds SlabW1822.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem ridge_inner (hl : 324/10000 ≤ g) (hr : g ≤ 18184/10000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (1790/1000) with h|h
  · exact up_inner hl h hω
  rcases le_total g (1816/1000) with hu|hu
  · exact block1790 h hu hω
  exact section18184 hu hr hω

end Bilayer.Triad
