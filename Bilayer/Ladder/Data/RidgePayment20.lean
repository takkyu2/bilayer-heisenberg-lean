module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre20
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
def cross20 := contractRow64 48 2 centre20 R2p2
theorem crossed20 :
    Accurate 2 cross20 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) (some 0)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle20 tapeR2p2
    (by decide) (by decide) rfl

theorem pay20 :
    charge 32 cross20 u2 q20 = 612743350892543455813291128940267134137784448507095582691049684509834446421033994904726230160904 := by decide +kernel

end SquareBand.Input.Ridge
