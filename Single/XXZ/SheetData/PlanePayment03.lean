module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre03
public import XXZ.SheetData.PlaneWingR0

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
def cross03 := contractRow 32 3 centre03 R0p3
theorem crossed03 :
    Accurate 3 cross03 (viewMat table (fun b => diagonal (probIn b)) true false
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle03 tapeR0p3
    (by decide) (by decide) rfl

theorem pay03 :
    charge 128 cross03 u0 round00 = 167105888765502717220463064614236114652153197977708327878801525175420623981118271027444033067406 ∧
    charge 128 cross03 u0 round01 = 94890472110947614297992622971883189145086228226638456203233592164134992488878294523691240073824 ∧
    charge 128 cross03 u0 round02 = 94867519169446921850811260922275881689845589925920347088637399490135947914657083196996265998386 := by decide +kernel

end SquareBand.Input.Plane
