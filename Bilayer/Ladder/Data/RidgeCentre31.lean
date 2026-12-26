module

public import Bilayer.Ladder.Data.RidgeWingL3
public import Bilayer.Ladder.Data.RidgePayment22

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
def centre31 := quartet 48 2 10 L3p2
  (openLetters 48 true true raw1 (initial 2)) (openLetters 48 true true raw1 (toggle 1 (tip 2 true) (initial 2)))

theorem paid31 : approved 48 2 10 L3p2
  (openLetters 48 true true raw1 (initial 2)) (openLetters 48 true true raw1 (toggle 1 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle31 :
    Tape64 true true (leftPart table true 2) (leftHit table true true 2 (some 1))
      rho1 centre31 :=
  last_tape64 (a := (some 1)) tapeL3p2 tag1 (tag1.hit 1 (tip 2 true)) (by decide) (by decide) paid31

end SquareBand.Input.Ridge
