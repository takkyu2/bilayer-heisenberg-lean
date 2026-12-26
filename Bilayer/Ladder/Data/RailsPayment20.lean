module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre20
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
def cross20 := contractRow 32 2 centre20 R2p2
theorem crossed20 :
    Accurate 2 cross20 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 2) (some 0)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle20 tapeR2p2
    (by decide) (by decide) rfl

theorem pay20 :
    charge 32 cross20 u2 q20 = 639431853631573680035400723800153262521255369348367809836576902609550240271440461022809832195950 := by decide +kernel

end SquareBand.Input.Rails
