module

public import Bilayer.Ladder.Data.RailsWingL2
public import Bilayer.Ladder.Data.RailsPayment11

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
def centre20 := quartet 32 2 9 L2p2
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2)))

theorem paid20 : approved 32 2 9 L2p2
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 0 (tip 2 false) (initial 2))) = true := by decide +kernel

theorem middle20 :
    Tape true false (leftPart table true 2) (leftHit table true false 2 (some 0))
      rho1 centre20 :=
  last_tape (a := (some 0)) tapeL2p2 tag1 (tag1.hit 0 (tip 2 false)) (by decide) (by decide) paid20

end SquareBand.Input.Rails
