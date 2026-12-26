module

public import Bilayer.Ladder.Data.RidgeWingL1
public import Bilayer.Ladder.Data.RidgePayment10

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
def centre13 := quartet 48 2 10 L1p2
  (openLetters 48 true true raw0 (initial 2)) (openLetters 48 true true raw0 (initial 2))

theorem paid13 : approved 48 2 10 L1p2
  (openLetters 48 true true raw0 (initial 2)) (openLetters 48 true true raw0 (initial 2)) = true := by decide +kernel

theorem middle13 :
    Tape64 true true (leftPart table false 2) (leftHit table false true 2 none)
      rho0 centre13 :=
  last_tape64 (a := none) tapeL1p2 tag0 tag0 (by decide) (by decide) paid13

end SquareBand.Input.Ridge
