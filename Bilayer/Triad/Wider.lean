module

public import Bilayer.Quintic.Weave
public import Bilayer.Triad.Complete
public import Bilayer.Triad.High.SlabW1822
public import Bilayer.Triad.High.SlabW1831
public import Bilayer.Triad.High.SlabW1845

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem link1821 (hl : 1821/1000 ≤ g) (hr : g ≤ 1822/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 SlabW1821.witness SlabW1822.witness
      1821 1822 53328536 22529489 40000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1821.holds SlabW1822.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block1822 (hl : 1822/1000 ≤ g) (hr : g ≤ 1831/1000) (hω : Bulk g ω) :
    1/2000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 SlabW1822.witness SlabW1831.witness
      1822 1831 53328536 22529489 50000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1822.holds SlabW1831.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem block1831 (hl : 1831/1000 ≤ g) (hr : g ≤ 1845/1000) (hω : Bulk g ω) :
    1/10000 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 1 0 SlabW1831.witness SlabW1845.witness
      1831 1845 53328536 22529489 10000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1831.holds SlabW1845.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem section1835 (hl : 1831/1000 ≤ g) (hr : g ≤ 1835/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  have h : Quintic.Fast.fitsSector false 2 5 SlabW1831.witness SlabW1845.witness
      1831 1845 53328536 22529489 40000 := by
    unfold Quintic.Fast.fitsSector Quintic.Fast.coneTest Quintic.Fast.region
    simp only [Bool.false_eq_true, ↓reduceIte, show (5:ℤ) ≠ 0 by decide]
    unfold Quintic.Quint.ok
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel
  have hh := Quintic.Fast.sector_interval (e:=53328536) (t:=22529489)
    (fun hg => SquareBand.Input.Spur.line hg) SlabW1831.holds SlabW1845.holds h
    (g:=g) (by push_cast; linarith) (by push_cast; linarith)
    (by norm_num [Quintic.sector]; linarith) hω
  exact le_trans (by norm_num) hh

theorem wide_middle (hl : 281/10000 ≤ g) (hr : g ≤ 1835/1000) (hω : Bulk g ω) :
    1/2500 ≤ bragg ω := by
  rcases le_total g (1821/1000) with h|h
  · exact middle_band hl h hω
  rcases le_total g (1822/1000) with h₁|h₁
  · exact link1821 h h₁ hω
  rcases le_total g (1831/1000) with h₂|h₂
  · exact le_trans (by norm_num) (block1822 h₁ h₂ hω)
  exact section1835 h₂ hr hω

theorem wide_outer (hl : 24/1000 ≤ g) (hr : g ≤ 1845/1000) (hω : Bulk g ω) :
    1/20000 ≤ bragg ω := by
  rcases le_total g (1821/1000) with h|h
  · exact outer_band hl (by linarith) hω
  rcases le_total g (1831/1000) with h₁|h₁
  · exact le_trans (by norm_num) (wide_middle (by linarith) (by linarith) hω)
  exact le_trans (by norm_num) (block1831 h₁ hr hω)

theorem wide_ordered (hl : 24/1000 ≤ g) (hr : g ≤ 1845/1000) : g ∈ ordered :=
  ⟨by linarith, fun _ h => lt_of_lt_of_le (by norm_num) (wide_outer hl hr h)⟩

end Bilayer.Triad
