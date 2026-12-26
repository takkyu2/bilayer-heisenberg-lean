module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre30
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
def cross30 := contractRow 32 3 centre30 R3p3
theorem crossed30 :
    Accurate 3 cross30 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle30 tapeR3p3
    (by decide) (by decide) rfl

theorem pay30 :
    charge 128 cross30 u3 q30 = 668500431839548222423967704335653315889948869556720771537246884436269636256269218925040824056096 := by decide +kernel

end SquareBand.Input.Plane
