module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre23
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
def cross23 := contractRow 32 3 centre23 R2p3
theorem crossed23 :
    Accurate 3 cross23 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle23 tapeR2p3
    (by decide) (by decide) rfl

theorem pay23 :
    charge 128 cross23 u2 round20 = 167105939023876422850263310738654574907693343252254070779835414058413320699239194548026827772961 ∧
    charge 128 cross23 u2 round21 = 94890421398013611088435666780898930690746900576075725524010016305417781741065428134009480302624 ∧
    charge 128 cross23 u2 round22 = 94867577376957010727617574507049487346784682493478618495327576529171298264989261710079003391813 := by decide +kernel

end SquareBand.Input.Plane
