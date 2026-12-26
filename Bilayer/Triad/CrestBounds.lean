module

public import Bilayer.Quintic.Weave
public import Bilayer.Taper.Interval
public import Bilayer.Triad.High.SlabW1816
public import Bilayer.Triad.High.SlabW1822
public import Bilayer.Triad.High.SlabW1831Dense
public import Bilayer.Triad.High.SlabW1840
public import Bilayer.Triad.High.SlabW1851Dense
public import Bilayer.Triad.High.SlabW1856

@[expose] public section
noncomputable section

namespace Bilayer.Triad
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {g : ℝ} {ω : State}

set_option maxRecDepth 300000
set_option maxHeartbeats 0
set_option Elab.async false

theorem crest1816_100000_ok : Quintic.Oriented.fitsSector false 1 0 SlabW1816.witness SlabW1822.witness
    1816 1822 52416435 23059368 100000 := by
  unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Quintic.Oriented.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem crest1822_100000_ok : Quintic.Oriented.fitsSector false 41 4 SlabW1822.witness SlabW1831.Dense.witness
    1822 1831 52416435 23059368 100000 := by
  unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
  simp only [Bool.false_eq_true, ↓reduceIte, show (4:ℤ) ≠ 0 by decide]
  unfold Quintic.Oriented.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem crest1831_40000_ok : Quintic.Oriented.fitsSector false 1 0 SlabW1831.Dense.witness SlabW1840.witness
    1831 1840 52416435 23059368 40000 := by
  unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Quintic.Oriented.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem crest1840_40000_ok : Quintic.Oriented.fitsSector false 1 0 SlabW1840.witness SlabW1851.Dense.witness
    1840 1851 52416435 23059368 40000 := by
  unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Quintic.Oriented.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem crest1851_40000_ok : Quintic.Oriented.fitsSector false 4 121 SlabW1851.Dense.witness SlabW1856.witness
    1851 1856 52416435 23059368 40000 := by
  unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
  simp only [Bool.false_eq_true, ↓reduceIte, show (121:ℤ) ≠ 0 by decide]
  unfold Quintic.Oriented.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem crest1851_5000_ok : Quintic.Oriented.fitsSector false 1 0 SlabW1851.Dense.witness SlabW1856.witness
    1851 1856 52416435 23059368 5000 := by
  unfold Quintic.Oriented.fitsSector Quintic.Oriented.coneTest Quintic.Oriented.region
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold Quintic.Oriented.ok
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Bilayer.Triad
