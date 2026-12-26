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

theorem all_zeroLine16 : Verified (Dots.closed ∘ signed) 16 1 := scanned (by decide +kernel)

theorem all_zeroLine17 : Verified (Dots.closed ∘ signed) 17 1 := scanned (by decide +kernel)

theorem all_zeroLine18 : Verified (Dots.closed ∘ signed) 18 1 := scanned (by decide +kernel)

theorem all_zeroLine19 : Verified (Dots.closed ∘ signed) 19 1 := scanned (by decide +kernel)

theorem all_zeroLine20 : Verified (Dots.closed ∘ signed) 20 1 := scanned (by decide +kernel)

theorem all_zeroLine21 : Verified (Dots.closed ∘ signed) 21 1 := scanned (by decide +kernel)

theorem all_zeroLine22 : Verified (Dots.closed ∘ signed) 22 1 := scanned (by decide +kernel)

theorem all_zeroLine23 : Verified (Dots.closed ∘ signed) 23 1 := scanned (by decide +kernel)

theorem all_zeroBlock16 : Verified (Dots.closed ∘ signed) 16 8 :=
  (@Verified.join (Dots.closed ∘ signed) 16 4 4
  (@Verified.join (Dots.closed ∘ signed) 16 2 2
  (@Verified.join (Dots.closed ∘ signed) 16 1 1
  all_zeroLine16
  all_zeroLine17)
  (@Verified.join (Dots.closed ∘ signed) 18 1 1
  all_zeroLine18
  all_zeroLine19))
  (@Verified.join (Dots.closed ∘ signed) 20 2 2
  (@Verified.join (Dots.closed ∘ signed) 20 1 1
  all_zeroLine20
  all_zeroLine21)
  (@Verified.join (Dots.closed ∘ signed) 22 1 1
  all_zeroLine22
  all_zeroLine23)))

end XY.Square.Layers.Both.Atlas.Start
