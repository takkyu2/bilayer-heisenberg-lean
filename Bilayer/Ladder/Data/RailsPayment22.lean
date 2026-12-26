module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre22
public import Bilayer.Ladder.Data.RailsWingR2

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
def cross22 := contractRow 32 2 centre22 R2p2
theorem crossed22 :
    Accurate 2 cross22 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle22 tapeR2p2
    (by decide) (by decide) rfl

theorem pay22 :
    charge 32 cross22 u2 q22 = 248360157158486833690558378954999947295721598148567938468704419630236761780514691270561111546752 := by decide +kernel

end SquareBand.Input.Rails
