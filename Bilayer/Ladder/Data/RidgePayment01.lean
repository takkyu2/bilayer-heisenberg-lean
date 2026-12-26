module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre01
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
def cross01 := contractRow64 48 2 centre01 R0p2
theorem crossed01 :
    Accurate 2 cross01 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) (some 1)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle01 tapeR0p2
    (by decide) (by decide) rfl

theorem pay01 :
    charge 32 cross01 u0 q01 = 247008801464960237466941694250334384893294627919698107885437993050612978564091924969584645615314 := by decide +kernel

end SquareBand.Input.Ridge
