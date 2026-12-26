module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre11
public import Bilayer.Ladder.Data.RidgeWingR1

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
def cross11 := contractRow64 48 2 centre11 R1p2
theorem crossed11 :
    Accurate 2 cross11 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) (some 1)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle11 tapeR1p2
    (by decide) (by decide) rfl

theorem pay11 :
    charge 32 cross11 u1 q11 = 247185975444267720586157516318862484616257138915902582848799867983065070776364210026060525079086 := by decide +kernel

end SquareBand.Input.Ridge
