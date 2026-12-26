module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre00
public import Bilayer.Ladder.Data.SpurWingR0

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
def cross00 := contractRow 32 2 centre00 R0p2
theorem crossed00 :
    Accurate 2 cross00 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle00 tapeR0p2
    (by decide) (by decide) rfl

theorem pay00 :
    charge 32 cross00 u0 q00 = 632438161503984060377804638243911704910901446495198745235869773913185431786014207084323835177578 := by decide +kernel

end SquareBand.Input.Spur
