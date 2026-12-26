module

public import XXZ.SheetData.PlaneWingL3
public import XXZ.SheetData.PlanePayment22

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
def centre31 := quartet 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2)))

theorem paid31 : approved 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 1 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle31 :
    Tape true true (leftPart table false 3) (leftHit table false true 3 (some 1))
      rho0 centre31 :=
  last_tape (a := (some 1)) tapeL3p3 tag1 (tag1.hit 1 (tip 2 true)) (by decide) (by decide) paid31

end SquareBand.Input.Plane
