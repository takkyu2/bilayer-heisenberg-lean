module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre31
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
def cross31 := contractRow 32 3 centre31 R3p3
theorem crossed31 :
    Accurate 3 cross31 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle31 tapeR3p3
    (by decide) (by decide) rfl

theorem pay31 :
    charge 128 cross31 u3 q31 = 379884501968501388480651915194816968728477034056165856383919578611046298516897607781758901178016 := by decide +kernel

end SquareBand.Input.Plane
