module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre12
public import Bilayer.Ladder.Data.RailsWingR1

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Rails

open SquareBand.Film
def cross12 := contractRow 32 2 centre12 R1p2
theorem crossed12 :
    Accurate 2 cross12 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle12 tapeR1p2
    (by decide) (by decide) rfl

theorem pay12 :
    charge 32 cross12 u1 q12 = 248521700957650908886687498243131439769305020719618797144898595067712931449523664246680550740282 := by decide +kernel

end SquareBand.Input.Rails
