module

public import XXZ.SheetData.PlaneWingL3
public import XXZ.SheetData.PlanePayment30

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
def centre33 := quartet 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2))

theorem paid33 : approved 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (initial 2)) = true := by decide +kernel

theorem middle33 :
    Tape true true (leftPart table false 3) (leftHit table false true 3 none)
      rho0 centre33 :=
  last_tape (a := none) tapeL3p3 tag1 tag1 (by decide) (by decide) paid33

end SquareBand.Input.Plane
