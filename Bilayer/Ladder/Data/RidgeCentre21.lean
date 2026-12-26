module

public import Bilayer.Ladder.Data.RidgeWingL2
public import Bilayer.Ladder.Data.RidgePayment12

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
def centre21 := quartet 48 2 10 L2p2
  (openLetters 48 true false raw1 (initial 2)) (openLetters 48 true false raw1 (toggle 1 (tip 2 false) (initial 2)))

theorem paid21 : approved 48 2 10 L2p2
  (openLetters 48 true false raw1 (initial 2)) (openLetters 48 true false raw1 (toggle 1 (tip 2 false) (initial 2))) = true := by decide +kernel

theorem middle21 :
    Tape64 true false (leftPart table true 2) (leftHit table true false 2 (some 1))
      rho1 centre21 :=
  last_tape64 (a := (some 1)) tapeL2p2 tag1 (tag1.hit 1 (tip 2 false)) (by decide) (by decide) paid21

end SquareBand.Input.Ridge
