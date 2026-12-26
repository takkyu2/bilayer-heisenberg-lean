module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RailsCentre13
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
def cross13 := contractRow 32 2 centre13 R1p2
theorem crossed13 :
    Accurate 2 cross13 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle13 tapeR1p2
    (by decide) (by decide) rfl

theorem pay13 :
    charge 32 cross13 u1 round10 = 159569022023133472804402346812095282221430974655291327338581927205945837002349760426291725815991 ∧
    charge 32 cross13 u1 round11 = 60784950970644810726628887637343817129638940241039366118414283754861421550926798111292629834381 ∧
    charge 32 cross13 u1 round12 = 62130425239412657924073202032956586956274625539123407329900138497553858380921299716945619096130 := by decide +kernel

end SquareBand.Input.Rails
