module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre22
public import XXZ.SheetData.PlaneWingR2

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
def cross22 := contractRow 32 3 centre22 R2p3
theorem crossed22 :
    Accurate 3 cross22 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle22 tapeR2p3
    (by decide) (by decide) rfl

theorem pay22 :
    charge 128 cross22 u2 q22 = 379470309507828457879475690660101977335518057227418851434666816642456839635193248077052869014380 := by decide +kernel

end SquareBand.Input.Plane
