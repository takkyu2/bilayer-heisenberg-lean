module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre03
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
def cross03 := contractRow 32 2 centre03 R0p2
theorem crossed03 :
    Accurate 2 cross03 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle03 tapeR0p2
    (by decide) (by decide) rfl

theorem pay03 :
    charge 32 cross03 u0 round00 = 158109540375995727677208710567155824673307156326703122135074234272162939575825297282219423350209 ∧
    charge 32 cross03 u0 round01 = 62092474977183368890613167125614320662772448549537061034456605400621268046960923123932401831639 ∧
    charge 32 cross03 u0 round02 = 62042483224960465108722677844550284415263573569475272558272022923538975947311272022717165082953 := by decide +kernel

end SquareBand.Input.Spur
