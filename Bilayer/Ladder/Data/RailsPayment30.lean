module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre30
public import Bilayer.Ladder.Data.RailsWingR3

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
def cross30 := contractRow 32 2 centre30 R3p2
theorem crossed30 :
    Accurate 2 cross30 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle30 tapeR3p2
    (by decide) (by decide) rfl

theorem pay30 :
    charge 32 cross30 u3 q30 = 638287529816983486695077512246122480692522967715951463910041047229114073702236656656494986064284 := by decide +kernel

end SquareBand.Input.Rails
