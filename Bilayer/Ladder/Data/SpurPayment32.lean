module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre32
public import Bilayer.Ladder.Data.SpurWingR3

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Spur

open SquareBand.Film
def cross32 := contractRow 32 2 centre32 R3p2
theorem crossed32 :
    Accurate 2 cross32 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle32 tapeR3p2
    (by decide) (by decide) rfl

theorem pay32 :
    charge 32 cross32 u3 q32 = 244710213923300807131965102893650631648201734424304707770226690672073232474591598269760549757842 := by decide +kernel

end SquareBand.Input.Spur
