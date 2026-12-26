module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre31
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
def cross31 := contractRow 32 2 centre31 R3p2
theorem crossed31 :
    Accurate 2 cross31 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle31 tapeR3p2
    (by decide) (by decide) rfl

theorem pay31 :
    charge 32 cross31 u3 q31 = 248842206192631076863849502507097242380939563837159176382529676866344763393854094642509239692094 := by decide +kernel

end SquareBand.Input.Rails
