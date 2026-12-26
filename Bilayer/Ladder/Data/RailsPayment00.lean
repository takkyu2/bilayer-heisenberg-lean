module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre00
public import Bilayer.Ladder.Data.RailsWingR0

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Rails

open SquareBand.Film
def cross00 := contractRow 32 2 centre00 R0p2
theorem crossed00 :
    Accurate 2 cross00 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle00 tapeR0p2
    (by decide) (by decide) rfl

theorem pay00 :
    charge 32 cross00 u0 q00 = 639428708878924229402353425289549165296894669564547799403417587895028782250017030887450696344018 := by decide +kernel

end SquareBand.Input.Rails
