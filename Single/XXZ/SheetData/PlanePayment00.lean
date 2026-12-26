module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre00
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
def cross00 := contractRow 32 3 centre00 R0p3
theorem crossed00 :
    Accurate 3 cross00 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle00 tapeR0p3
    (by decide) (by decide) rfl

theorem pay00 :
    charge 128 cross00 u0 q00 = 668423555062012402220088854555118592023062927621690799104166632666486834955903990985907656726252 := by decide +kernel

end SquareBand.Input.Plane
