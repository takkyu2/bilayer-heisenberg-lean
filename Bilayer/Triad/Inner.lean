module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Complete
public import Bilayer.Triad.High.SlabW1774
public import Bilayer.Triad.High.SlabW1790

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem section177 (hl : 1766/1000 ≤ g) (hr : g ≤ 1770/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 4 5 Twelve.SlabW1766.witness Flips.SlabW1775.witness
      1766 1775 53328536 22529489 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte, show (5:ℤ) ≠ 0 by decide]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) Twelve.SlabW1766.holds Flips.SlabW1775.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem section1774 (hl : 1770/1000 ≤ g) (hr : g ≤ 1774/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector true 1 1 Twelve.SlabW1766.witness SlabW1774.witness
      1766 1774 53328536 22529489 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) Twelve.SlabW1766.holds SlabW1774.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block1774 (hl : 1774/1000 ≤ g) (hr : g ≤ 1790/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 SlabW1774.witness SlabW1790.witness
      1774 1790 53328536 22529489 100000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1774.holds SlabW1790.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem up_inner (hl : 324/10000 ≤ g) (hr : g ≤ 1790/1000) (hω : Bulk g ω) :
    1/1000 ≤ bragg ω := by
  rcases le_total g (1766/1000) with h|h
  · exact inner_band hl h hω
  rcases le_total g (1770/1000) with hu|hu
  · exact section177 h hu hω
  rcases le_total g (1774/1000) with hv|hv
  · exact section1774 hu hv hω
  exact block1774 hv hr hω

end Bilayer.Triad
