module

public import Bilayer.Ladder.Data.RailsWingL0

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
def centre01 := quartet 32 2 9 L0p2
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2)))

theorem paid01 : approved 32 2 9 L0p2
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 1 (tip 2 false) (initial 2))) = true := by decide +kernel

theorem middle01 :
    Tape true false (leftPart table false 2) (leftHit table false false 2 (some 1))
      rho0 centre01 :=
  last_tape (a := (some 1)) tapeL0p2 tag0 (tag0.hit 1 (tip 2 false)) (by decide) (by decide) paid01

end SquareBand.Input.Rails
