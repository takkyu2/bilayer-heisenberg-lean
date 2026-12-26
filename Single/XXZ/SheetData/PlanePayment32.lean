module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre32
public import XXZ.SheetData.PlaneWingR3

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
def cross32 := contractRow 32 3 centre32 R3p3
theorem crossed32 :
    Accurate 3 cross32 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle32 tapeR3p3
    (by decide) (by decide) rfl

theorem pay32 :
    charge 128 cross32 u3 q32 = 379792910773660454971408512993047852007838555970732564226257123089418827585594205764310684475058 := by decide +kernel

end SquareBand.Input.Plane
