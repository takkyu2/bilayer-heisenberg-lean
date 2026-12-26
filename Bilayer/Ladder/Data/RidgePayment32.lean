module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre32
public import Bilayer.Ladder.Data.RidgeWingR3

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Ridge

open SquareBand.Film
def cross32 := contractRow64 48 2 centre32 R3p2
theorem crossed32 :
    Accurate 2 cross32 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) (some 2)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle32 tapeR3p2
    (by decide) (by decide) rfl

theorem pay32 :
    charge 32 cross32 u3 q32 = 246893955242988417874596689273416621826749999317838419960749504380219560165500477483452552124644 := by decide +kernel

end SquareBand.Input.Ridge
