module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre21
public import Bilayer.Ladder.Data.RidgeWingR2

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
def cross21 := contractRow64 48 2 centre21 R2p2
theorem crossed21 :
    Accurate 2 cross21 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) (some 1)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle21 tapeR2p2
    (by decide) (by decide) rfl

theorem pay21 :
    charge 32 cross21 u2 q21 = 247231741328835080605470092877890389002029096840635893156933372918110862433849583198414097042332 := by decide +kernel

end SquareBand.Input.Ridge
