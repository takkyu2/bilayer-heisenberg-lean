module

public import Bilayer.Ladder.Data.RailsWingL3
public import Bilayer.Ladder.Data.RailsPayment23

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
def centre32 := quartet 32 2 9 L3p2
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2)))

theorem paid32 : approved 32 2 9 L3p2
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle32 :
    Tape true true (leftPart table true 2) (leftHit table true true 2 (some 2))
      rho1 centre32 :=
  last_tape (a := (some 2)) tapeL3p2 tag1 (tag1.hit 2 (tip 2 true)) (by decide) (by decide) paid32

end SquareBand.Input.Rails
