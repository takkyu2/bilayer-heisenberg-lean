module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre20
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
def cross20 := contractRow 32 3 centre20 R2p3
theorem crossed20 :
    Accurate 3 cross20 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle20 tapeR2p3
    (by decide) (by decide) rfl

theorem pay20 :
    charge 128 cross20 u2 q20 = 668423756095507113156966251606070846946698022973578042909682496228641305469850689210144621111478 := by decide +kernel

end SquareBand.Input.Plane
