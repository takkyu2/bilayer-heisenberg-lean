module

public import XXZ.FilmCharge
public import Bilayer.Ladder.Data.RidgeCentre13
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
def cross13 := contractRow64 48 2 centre13 R1p2
theorem crossed13 :
    Accurate 2 cross13 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 2) none) :=
  Tape64.accurate (ρ := fun b => diagonal (probIn b)) middle13 tapeR1p2
    (by decide) (by decide) rfl

theorem pay13 :
    charge 32 cross13 u1 round10 = 152780681342820656971482717861199288236668847816337525675483337568759545909800042018790047838660 ∧
    charge 32 cross13 u1 round11 = 61796493861066323765810199487390744402086424284066058545669936297063725471564242810749286193774 ∧
    charge 32 cross13 u1 round12 = 61724270643834925844573585259343697957173810551055231374564316781877581177657939259237591474996 := by decide +kernel

end SquareBand.Input.Ridge
