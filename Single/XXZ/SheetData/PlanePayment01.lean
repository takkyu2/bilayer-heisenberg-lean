module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre01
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
def cross01 := contractRow 32 3 centre01 R0p3
theorem crossed01 :
    Accurate 3 cross01 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle01 tapeR0p3
    (by decide) (by decide) rfl

theorem pay01 :
    charge 128 cross01 u0 q01 = 379561888443791184297744302968145393972133990440589275350137140029880929299415641777232611692808 := by decide +kernel

end SquareBand.Input.Plane
