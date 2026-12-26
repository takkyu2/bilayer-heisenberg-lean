module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre10
public import Bilayer.Ladder.Data.RailsWingR1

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
def cross10 := contractRow 32 2 centre10 R1p2
theorem crossed10 :
    Accurate 2 cross10 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle10 tapeR1p2
    (by decide) (by decide) rfl

theorem pay10 :
    charge 32 cross10 u1 q10 = 638276088092533059737109604204984967064459072955659698487761300026066892716524115291638674691414 := by decide +kernel

end SquareBand.Input.Rails
