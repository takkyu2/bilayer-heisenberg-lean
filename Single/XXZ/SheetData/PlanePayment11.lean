module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre11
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
def cross11 := contractRow 32 3 centre11 R1p3
theorem crossed11 :
    Accurate 3 cross11 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle11 tapeR1p3
    (by decide) (by decide) rfl

theorem pay11 :
    charge 128 cross11 u1 q11 = 379883637350216022226333183523559172761948930733523956555581630261171856568468357262262354277028 := by decide +kernel

end SquareBand.Input.Plane
