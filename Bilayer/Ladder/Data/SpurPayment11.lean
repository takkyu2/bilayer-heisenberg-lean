module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre11
public import Bilayer.Ladder.Data.SpurWingR1

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Spur

open SquareBand.Film
def cross11 := contractRow 32 2 centre11 R1p2
theorem crossed11 :
    Accurate 2 cross11 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle11 tapeR1p2
    (by decide) (by decide) rfl

theorem pay11 :
    charge 32 cross11 u1 q11 = 245004651725777331210840370305177260926201371755504491770432472489352189739109848354620058974574 := by decide +kernel

end SquareBand.Input.Spur
