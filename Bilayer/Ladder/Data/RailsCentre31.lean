module

public import Bilayer.Ladder.Data.RailsWingL3
public import Bilayer.Ladder.Data.RailsPayment22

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
def centre31 := quartet 32 2 9 L3p2
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2)))

theorem paid31 : approved 32 2 9 L3p2
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle31 :
    Tape true true (leftPart table true 2) (leftHit table true true 2 (some 1))
      rho1 centre31 :=
  last_tape (a := (some 1)) tapeL3p2 tag1 (tag1.hit 1 (tip 2 true)) (by decide) (by decide) paid31

end SquareBand.Input.Rails
