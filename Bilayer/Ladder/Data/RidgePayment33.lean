module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre33
public import Bilayer.Ladder.Data.RidgeWingR3

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Ridge

open SquareBand.Film
def cross33 := contractRow64 48 2 centre33 R3p2
theorem crossed33 :
    Accurate 2 cross33 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 2) none) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle33 tapeR3p2
    (by decide) (by decide) rfl

theorem pay33 :
    charge 32 cross33 u3 round30 = 152780681318258003721548825681934217593261704137184222270742569779567056950660675384737382851408 ∧
    charge 32 cross33 u3 round31 = 61797274369719479147549087513043700356570243414867736020079534749269503625766072542317242754728 ∧
    charge 32 cross33 u3 round32 = 61723488810746631352833617349715608235924551762033631329208213405135160826039889670363839155920 := by decide +kernel

end SquareBand.Input.Ridge
