module

public import XXZ.SheetData.PlaneWingL2
public import XXZ.SheetData.PlanePayment20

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
def centre23 := quartet 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (initial 2))

theorem paid23 : approved 32 3 11 L2p3
  (openLetters 32 true false raw1 (initial 2)) (openLetters 32 true false raw1 (initial 2)) = true := by decide +kernel

theorem middle23 :
    Tape true false (leftPart table false 3) (leftHit table false false 3 none)
      rho0 centre23 :=
  last_tape (a := none) tapeL2p3 tag1 tag1 (by decide) (by decide) paid23

end SquareBand.Input.Plane
