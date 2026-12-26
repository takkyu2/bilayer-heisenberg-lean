module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre03
public import Bilayer.Ladder.Data.RidgeWingR0

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Ridge

open SquareBand.Film
def cross03 := contractRow64 48 2 centre03 R0p2
theorem crossed03 :
    Accurate 2 cross03 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) none) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle03 tapeR0p2
    (by decide) (by decide) rfl

theorem pay03 :
    charge 32 cross03 u0 round00 = 153185783634469961767244732007510171293834138568878195184244783457087765848562503954384296784454 ∧
    charge 32 cross03 u0 round01 = 61752200366239823570105017542804388009596220228325972805497902259978311888445216178011072029023 ∧
    charge 32 cross03 u0 round02 = 61734748840287229781299363255002488806657302340227242769494081006565267661112011945797767915709 := by decide +kernel

end SquareBand.Input.Ridge
