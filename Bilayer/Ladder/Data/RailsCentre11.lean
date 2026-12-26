module

public import Bilayer.Ladder.Data.RailsWingL1
public import Bilayer.Ladder.Data.RailsPayment02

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
def centre11 := quartet 32 2 9 L1p2
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2)))

theorem paid11 : approved 32 2 9 L1p2
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 1 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle11 :
    Tape true true (leftPart table false 2) (leftHit table false true 2 (some 1))
      rho0 centre11 :=
  last_tape (a := (some 1)) tapeL1p2 tag0 (tag0.hit 1 (tip 2 true)) (by decide) (by decide) paid11

end SquareBand.Input.Rails
