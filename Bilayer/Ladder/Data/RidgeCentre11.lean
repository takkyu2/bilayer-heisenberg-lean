module

public import Bilayer.Ladder.Data.RidgeWingL1
public import Bilayer.Ladder.Data.RidgePayment02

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
def centre11 := quartet 48 2 10 L1p2
  (openLetters 48 true true raw0 (initial 2)) (openLetters 48 true true raw0 (toggle 1 (tip 2 true) (initial 2)))

theorem paid11 : approved 48 2 10 L1p2
  (openLetters 48 true true raw0 (initial 2)) (openLetters 48 true true raw0 (toggle 1 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle11 :
    Tape64 true true (leftPart table false 2) (leftHit table false true 2 (some 1))
      rho0 centre11 :=
  last_tape64 (a := (some 1)) tapeL1p2 tag0 (tag0.hit 1 (tip 2 true)) (by decide) (by decide) paid11

end SquareBand.Input.Ridge
