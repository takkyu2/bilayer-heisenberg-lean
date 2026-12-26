module

public import XXZ.SheetData.PlaneWingL0

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Plane

open SquareBand.Film
def centre02 := quartet 32 3 11 L0p3
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2)))

theorem paid02 : approved 32 3 11 L0p3
  (openLetters 32 true false raw0 (initial 2)) (openLetters 32 true false raw0 (toggle 2 (tip 2 false) (initial 2))) = true := by decide +kernel

theorem middle02 :
    Tape true false (leftPart table true 3) (leftHit table true false 3 (some 2))
      rho1 centre02 :=
  last_tape (a := (some 2)) tapeL0p3 tag0 (tag0.hit 2 (tip 2 false)) (by decide) (by decide) paid02

end SquareBand.Input.Plane
