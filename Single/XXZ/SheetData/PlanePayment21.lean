module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre21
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
def cross21 := contractRow 32 3 centre21 R2p3
theorem crossed21 :
    Accurate 3 cross21 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle21 tapeR2p3
    (by decide) (by decide) rfl

theorem pay21 :
    charge 128 cross21 u2 q21 = 379561685592054379173655075271741160333974497605034772143200929722899949117222798698271128178540 := by decide +kernel

end SquareBand.Input.Plane
