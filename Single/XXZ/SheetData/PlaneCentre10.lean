module

public import XXZ.SheetData.PlaneWingL1
public import XXZ.SheetData.PlanePayment01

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
def centre10 := quartet 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2)))

theorem paid10 : approved 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (toggle 0 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle10 :
    Tape true true (leftPart table true 3) (leftHit table true true 3 (some 0))
      rho1 centre10 :=
  last_tape (a := (some 0)) tapeL1p3 tag0 (tag0.hit 0 (tip 2 true)) (by decide) (by decide) paid10

end SquareBand.Input.Plane
