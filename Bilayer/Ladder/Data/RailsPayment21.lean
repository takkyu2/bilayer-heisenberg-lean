module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre21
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
def cross21 := contractRow 32 2 centre21 R2p2
theorem crossed21 :
    Accurate 2 cross21 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) (some 1)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle21 tapeR2p2
    (by decide) (by decide) rfl

theorem pay21 :
    charge 32 cross21 u2 q21 = 248644265433946840760230059918247541200018707715935740865106228244913536330252533946776826825124 := by decide +kernel

end SquareBand.Input.Rails
