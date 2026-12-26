module

public import Bilayer.Pole.Transport

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Ward
open XY (Op ev filterOp)

variable {P : Period} {n : ℕ} {g : ℝ}

set_option maxHeartbeats 350000

/- The single-layer library uses a fixed enumeration of bit strings.
The period formulation uses the product enumeration. -/
theorem physical_spectral (u w : Wave P) (t : ℝ) :
    (ev (X:=Site P) w (filterOp (excitation P u) t)).re = spectral P u w t := by
  unfold ev filterOp spectral
  dsimp only
  congr!

theorem physical_moment (u w : Wave P) (k : ℕ) :
    (ev (X:=Site P) w (excitation P u ^ k)).re = energyMoment P u w k := by
  have he : XY.configFintype (Site P) = (Pi.instFintype : Fintype (Config P)) :=
    Subsingleton.elim _ _
  unfold ev energyMoment pairing
  rw [he]

theorem filter_value (u w : Wave (box n g)) (hu : mass u = 1) (t : ℝ) :
    (ev (changeBasis g w) (filterOp (shifted u) t)).re =
      spectral (box n g) u w t := by
  rw [← transported,conjugate_filter,identify u hu]
  exact physical_spectral u w t

theorem moment_value (u w : Wave (box n g)) (hu : mass u = 1) (k : ℕ) :
    (ev (changeBasis g w) ((shifted u)^k)).re =
      energyMoment (box n g) u w k := by
  rw [← transported,conjugate_power,identify u hu]
  exact physical_moment u w k

end Bilayer.Pole
