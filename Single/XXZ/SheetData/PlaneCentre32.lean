module

public import XXZ.SheetData.PlaneWingL3
public import XXZ.SheetData.PlanePayment23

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
def centre32 := quartet 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2)))

theorem paid32 : approved 32 3 11 L3p3
  (openLetters 32 true true raw1 (initial 2)) (openLetters 32 true true raw1 (toggle 2 (tip 2 true) (initial 2))) = true := by decide +kernel

theorem middle32 :
    Tape true true (leftPart table false 3) (leftHit table false true 3 (some 2))
      rho0 centre32 :=
  last_tape (a := (some 2)) tapeL3p3 tag1 (tag1.hit 2 (tip 2 true)) (by decide) (by decide) paid32

end SquareBand.Input.Plane
