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

theorem all_zeroLine128 : Verified (Dots.closed ∘ signed) 128 1 := scanned (by decide +kernel)

theorem all_zeroLine129 : Verified (Dots.closed ∘ signed) 129 1 := scanned (by decide +kernel)

theorem all_zeroLine130 : Verified (Dots.closed ∘ signed) 130 1 := scanned (by decide +kernel)

theorem all_zeroLine131 : Verified (Dots.closed ∘ signed) 131 1 := scanned (by decide +kernel)

theorem all_zeroLine132 : Verified (Dots.closed ∘ signed) 132 1 := scanned (by decide +kernel)

theorem all_zeroLine133 : Verified (Dots.closed ∘ signed) 133 1 := scanned (by decide +kernel)

theorem all_zeroLine134 : Verified (Dots.closed ∘ signed) 134 1 := scanned (by decide +kernel)

theorem all_zeroLine135 : Verified (Dots.closed ∘ signed) 135 1 := scanned (by decide +kernel)

theorem all_zeroBlock128 : Verified (Dots.closed ∘ signed) 128 8 :=
  (@Verified.join (Dots.closed ∘ signed) 128 4 4
  (@Verified.join (Dots.closed ∘ signed) 128 2 2
  (@Verified.join (Dots.closed ∘ signed) 128 1 1
  all_zeroLine128
  all_zeroLine129)
  (@Verified.join (Dots.closed ∘ signed) 130 1 1
  all_zeroLine130
  all_zeroLine131))
  (@Verified.join (Dots.closed ∘ signed) 132 2 2
  (@Verified.join (Dots.closed ∘ signed) 132 1 1
  all_zeroLine132
  all_zeroLine133)
  (@Verified.join (Dots.closed ∘ signed) 134 1 1
  all_zeroLine134
  all_zeroLine135)))

end XY.Square.Layers.Both.Atlas.Start
