module

public import Bilayer.Iris.Start.Sum

/- Generated with scripts.iris_balance and scripts.iris_receipt. -/
@[expose] public section
noncomputable section
namespace XY.Square.Layers.Both.Atlas.Start
open Dots (Verified scanned Index)
open Dots.Atlas (rates Pages spread sumNat)

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000
set_option linter.style.longLine false

theorem all_zeroLine0 : Verified (Dots.closed ∘ signed) 0 1 := scanned (by decide +kernel)

theorem all_zeroLine1 : Verified (Dots.closed ∘ signed) 1 1 := scanned (by decide +kernel)

theorem all_zeroLine2 : Verified (Dots.closed ∘ signed) 2 1 := scanned (by decide +kernel)

theorem all_zeroLine3 : Verified (Dots.closed ∘ signed) 3 1 := scanned (by decide +kernel)

theorem all_zeroLine4 : Verified (Dots.closed ∘ signed) 4 1 := scanned (by decide +kernel)

theorem all_zeroLine5 : Verified (Dots.closed ∘ signed) 5 1 := scanned (by decide +kernel)

theorem all_zeroLine6 : Verified (Dots.closed ∘ signed) 6 1 := scanned (by decide +kernel)

theorem all_zeroLine7 : Verified (Dots.closed ∘ signed) 7 1 := scanned (by decide +kernel)

theorem all_zeroBlock0 : Verified (Dots.closed ∘ signed) 0 8 :=
  (@Verified.join (Dots.closed ∘ signed) 0 4 4
  (@Verified.join (Dots.closed ∘ signed) 0 2 2
  (@Verified.join (Dots.closed ∘ signed) 0 1 1
  all_zeroLine0
  all_zeroLine1)
  (@Verified.join (Dots.closed ∘ signed) 2 1 1
  all_zeroLine2
  all_zeroLine3))
  (@Verified.join (Dots.closed ∘ signed) 4 2 2
  (@Verified.join (Dots.closed ∘ signed) 4 1 1
  all_zeroLine4
  all_zeroLine5)
  (@Verified.join (Dots.closed ∘ signed) 6 1 1
  all_zeroLine6
  all_zeroLine7)))

end XY.Square.Layers.Both.Atlas.Start
