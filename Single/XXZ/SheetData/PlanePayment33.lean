module

public import XXZ.FilmCharge
public import XXZ.SheetData.PlaneCentre33
public import XXZ.SheetData.PlaneWingR3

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
def cross33 := contractRow 32 3 centre33 R3p3
theorem crossed33 :
    Accurate 3 cross33 (viewMat table (fun b => diagonal (probIn b)) false true
      (centerBit 3) none) :=
  Tape.accurate (ρ := fun b => diagonal (probIn b)) middle33 tapeR3p3
    (by decide) (by decide) rfl

theorem pay33 :
    charge 128 cross33 u3 round30 = 167125107959886875636460037634396654130413177189282484658740231009650892131495093168267821089399 ∧
    charge 128 cross33 u3 round31 = 94971125492125288855442500471243851669055779177291084600413064409391005326472398293456403073618 ∧
    charge 128 cross33 u3 round32 = 94948227693415046544586049936970340180466716097107088016975806034396042031624192849440492178824 := by decide +kernel

end SquareBand.Input.Plane
