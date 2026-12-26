module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre10
public import Bilayer.Ladder.Data.RidgeWingR1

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
def cross10 := contractRow64 48 2 centre10 R1p2
theorem crossed10 :
    Accurate 2 cross10 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) (some 0)) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle10 tapeR1p2
    (by decide) (by decide) rfl

theorem pay10 :
    charge 32 cross10 u1 q10 = 611122725371284317221484887117173132941800156760370815185327129359927086422834067420363102830586 := by decide +kernel

end SquareBand.Input.Ridge
