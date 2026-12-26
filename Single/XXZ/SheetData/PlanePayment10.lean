module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre10
public import XXZ.SheetData.PlaneWingR1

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
def cross10 := contractRow 32 3 centre10 R1p3
theorem crossed10 :
    Accurate 3 cross10 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle10 tapeR1p3
    (by decide) (by decide) rfl

theorem pay10 :
    charge 128 cross10 u1 q10 = 668497684562166879303592323853879486879763246667742870063558265842149614637468525620784089796186 := by decide +kernel

end SquareBand.Input.Plane
