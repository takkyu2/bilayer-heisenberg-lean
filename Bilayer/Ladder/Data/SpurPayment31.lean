module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre31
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
def cross31 := contractRow 32 2 centre31 R3p2
theorem crossed31 :
    Accurate 2 cross31 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle31 tapeR3p2
    (by decide) (by decide) rfl

theorem pay31 :
    charge 32 cross31 u3 q31 = 249058193127228568266846118386517705074094179358963215345687018122332862896404370703176528508052 := by decide +kernel

end SquareBand.Input.Spur
