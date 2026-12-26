module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.SpurCentre02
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
def cross02 := contractRow 32 2 centre02 R0p2
theorem crossed02 :
    Accurate 2 cross02 (viewMat table (fun b => diagonal (probIn b)) false false
      (centerBit 2) (some 2)) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle02 tapeR0p2
    (by decide) (by decide) rfl

theorem pay02 :
    charge 32 cross02 u0 q02 = 248169932899842327848008537249344369999385114330688452788203906535596709735478051096639875560780 := by decide +kernel

end SquareBand.Input.Spur
