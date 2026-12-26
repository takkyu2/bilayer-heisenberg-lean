module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre03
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
def cross03 := contractRow 32 2 centre03 R0p2
theorem crossed03 :
    Accurate 2 cross03 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle03 tapeR0p2
    (by decide) (by decide) rfl

theorem pay03 :
    charge 32 cross03 u0 round00 = 159857177219730811098799801414598470945526426796636524300769161871690767943562437607968711911318 ∧
    charge 32 cross03 u0 round01 = 62160173438305140002934397802790383742271918044108838126370957564517413214538650190863473739311 ∧
    charge 32 cross03 u0 round02 = 62072534379427629705646346953922319852440659946305199129295822081427302562918501137181839115653 := by decide +kernel

end SquareBand.Input.Rails
