module

public import XXZ.SheetData.PlaneWingL2
public import XXZ.SheetData.PlanePayment13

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
def centre22 := quartet 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2)))

theorem paid22 : approved 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (toggle 2 (tip 2 false) (initial 2))) = true := by decide +kernel

theorem middle22 :
    Tape true false (leftPart table false 3) (leftHit table false false 3 (some 2))
      rho0 centre22 :=
  last_tape (a := (some 2)) tapeL2p3 tag1 (tag1.hit 2 (tip 2 false)) (by decide) (by decide) paid22

end SquareBand.Input.Plane
