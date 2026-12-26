module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre13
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
def cross13 := contractRow 32 2 centre13 R1p2
theorem crossed13 :
    Accurate 2 cross13 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle13 tapeR1p2
    (by decide) (by decide) rfl

theorem pay13 :
    charge 32 cross13 u1 round10 = 157653865748687022052761809253544208923211337548831449450008053527378720814550861316588845593418 ∧
    charge 32 cross13 u1 round11 = 61251162931444087106995711439267302378169797186337031032598944952059491607254908103061817644554 ∧
    charge 32 cross13 u1 round12 = 62186135274947976403598829883885079999470420723668026426523991644072459076282416465415011291779 := by decide +kernel

end SquareBand.Input.Spur
