module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre02
public import Bilayer.Ladder.Data.RidgeWingR0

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
def cross02 := contractRow64 48 2 centre02 R0p2
theorem crossed02 :
    Accurate 2 cross02 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) (some 2)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle02 tapeR0p2
    (by decide) (by decide) rfl

theorem pay02 :
    charge 32 cross02 u0 q02 = 246938995361149442220796823161247954083981290947479395605479291431308135472033290776435482628194 := by decide +kernel

end SquareBand.Input.Ridge
