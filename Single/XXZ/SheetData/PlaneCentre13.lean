module

public import XXZ.SheetData.PlaneWingL1
public import XXZ.SheetData.PlanePayment10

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
def centre13 := quartet 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2))

theorem paid13 : approved 32 3 11 L1p3
  (openLetters 32 true true raw0 (initial 2)) (openLetters 32 true true raw0 (initial 2)) = true := by decide +kernel

theorem middle13 :
    Tape true true (leftPart table true 3) (leftHit table true true 3 none)
      rho1 centre13 :=
  last_tape (a := none) tapeL1p3 tag0 tag0 (by decide) (by decide) paid13

end SquareBand.Input.Plane
