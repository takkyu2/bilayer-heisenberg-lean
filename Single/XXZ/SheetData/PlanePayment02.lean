module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre02
public import XXZ.SheetData.PlaneWingR0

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
def cross02 := contractRow 32 3 centre02 R0p3
theorem crossed02 :
    Accurate 3 cross02 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle02 tapeR0p3
    (by decide) (by decide) rfl

theorem pay02 :
    charge 128 cross02 u0 q02 = 379470076677789348822436896994527426513522351970649994173491377705262646016930778942029679470576 := by decide +kernel

end SquareBand.Input.Plane
