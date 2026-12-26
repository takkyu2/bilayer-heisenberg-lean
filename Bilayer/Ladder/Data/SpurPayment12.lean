module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre12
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
def cross12 := contractRow 32 2 centre12 R1p2
theorem crossed12 :
    Accurate 2 cross12 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle12 tapeR1p2
    (by decide) (by decide) rfl

theorem pay12 :
    charge 32 cross12 u1 q12 = 248744541099792808190231214351928026581968124194077668755264386197805341411960827460293177950504 := by decide +kernel

end SquareBand.Input.Spur
