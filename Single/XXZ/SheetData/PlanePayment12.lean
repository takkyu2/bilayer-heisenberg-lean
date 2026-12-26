module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre12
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
def cross12 := contractRow 32 3 centre12 R1p3
theorem crossed12 :
    Accurate 3 cross12 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle12 tapeR1p3
    (by decide) (by decide) rfl

theorem pay12 :
    charge 128 cross12 u1 q12 = 379792051505446889252502092612306419815288718999822594757092097186392911120149028559998025314304 := by decide +kernel

end SquareBand.Input.Plane
