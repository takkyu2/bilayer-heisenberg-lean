module

public import Bilayer.Ladder.Data.RidgeWingL2
public import Bilayer.Ladder.Data.RidgePayment20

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
def centre23 := quartet 48 2 10 L2p2
  (openLetters 48 true false raw1 (initial 2)) (openLetters 48 true false raw1 (initial 2))

theorem paid23 : approved 48 2 10 L2p2
  (openLetters 48 true false raw1 (initial 2)) (openLetters 48 true false raw1 (initial 2)) = true := by decide +kernel

theorem middle23 :
    Tape64 true false (leftPart table true 2) (leftHit table true false 2 none)
      rho1 centre23 :=
  last_tape64 (a := none) tapeL2p2 tag1 tag1 (by decide) (by decide) paid23

end SquareBand.Input.Ridge
