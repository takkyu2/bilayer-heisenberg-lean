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

theorem all_zeroLine24 : Verified (Dots.closed ∘ signed) 24 1 := scanned (by decide +kernel)

theorem all_zeroLine25 : Verified (Dots.closed ∘ signed) 25 1 := scanned (by decide +kernel)

theorem all_zeroLine26 : Verified (Dots.closed ∘ signed) 26 1 := scanned (by decide +kernel)

theorem all_zeroLine27 : Verified (Dots.closed ∘ signed) 27 1 := scanned (by decide +kernel)

theorem all_zeroLine28 : Verified (Dots.closed ∘ signed) 28 1 := scanned (by decide +kernel)

theorem all_zeroLine29 : Verified (Dots.closed ∘ signed) 29 1 := scanned (by decide +kernel)

theorem all_zeroLine30 : Verified (Dots.closed ∘ signed) 30 1 := scanned (by decide +kernel)

theorem all_zeroLine31 : Verified (Dots.closed ∘ signed) 31 1 := scanned (by decide +kernel)

theorem all_zeroBlock24 : Verified (Dots.closed ∘ signed) 24 8 :=
  (@Verified.join (Dots.closed ∘ signed) 24 4 4
  (@Verified.join (Dots.closed ∘ signed) 24 2 2
  (@Verified.join (Dots.closed ∘ signed) 24 1 1
  all_zeroLine24
  all_zeroLine25)
  (@Verified.join (Dots.closed ∘ signed) 26 1 1
  all_zeroLine26
  all_zeroLine27))
  (@Verified.join (Dots.closed ∘ signed) 28 2 2
  (@Verified.join (Dots.closed ∘ signed) 28 1 1
  all_zeroLine28
  all_zeroLine29)
  (@Verified.join (Dots.closed ∘ signed) 30 1 1
  all_zeroLine30
  all_zeroLine31)))

end XY.Square.Layers.Both.Atlas.Start
