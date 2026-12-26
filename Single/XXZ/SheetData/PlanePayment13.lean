module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre13
public import XXZ.SheetData.PlaneWingR1

@[expose] public section
noncomputable section

open Matrix SquareBand.Strip SquareBand.Strip.Lanes SquareBand.Strip.Test
open scoped Kronecker

set_option maxRecDepth 20000
set_option maxHeartbeats 200000000
set_option Elab.async false
set_option exponentiation.threshold 1048576

namespace SquareBand.Input.Plane

open SquareBand.Film
def cross13 := contractRow 32 3 centre13 R1p3
theorem crossed13 :
    Accurate 3 cross13 (viewMat table (fun b => diagonal (probIn b)) true true
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle13 tapeR1p3
    (by decide) (by decide) rfl

theorem pay13 :
    charge 128 cross13 u1 round10 = 167124421140541539200237729153052030811176475825770551859803913396055645596234123995112359148454 ∧
    charge 128 cross13 u1 round11 = 94970909337553683349076840727079037950094530648866430018578819976398513643756280661047787289216 ∧
    charge 128 cross13 u1 round12 = 94948012876361714733911450090432664856222786330023442965407768579532269552449577480862486367395 := by decide +kernel

end SquareBand.Input.Plane
