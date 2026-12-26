module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre31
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
def cross31 := contractRow64 48 2 centre31 R3p2
theorem crossed31 :
    Accurate 2 cross31 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) (some 1)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle31 tapeR3p2
    (by decide) (by decide) rfl

theorem pay31 :
    charge 32 cross31 u3 q31 = 247189097478879539709169301486950006695731410727463899284802691714240992277055371858732613910434 := by decide +kernel

end SquareBand.Input.Ridge
