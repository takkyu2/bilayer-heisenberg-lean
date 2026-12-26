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

theorem all_zeroLine136 : Verified (Dots.closed ∘ signed) 136 1 := scanned (by decide +kernel)

theorem all_zeroLine137 : Verified (Dots.closed ∘ signed) 137 1 := scanned (by decide +kernel)

theorem all_zeroLine138 : Verified (Dots.closed ∘ signed) 138 1 := scanned (by decide +kernel)

theorem all_zeroLine139 : Verified (Dots.closed ∘ signed) 139 1 := scanned (by decide +kernel)

theorem all_zeroLine140 : Verified (Dots.closed ∘ signed) 140 1 := scanned (by decide +kernel)

theorem all_zeroLine141 : Verified (Dots.closed ∘ signed) 141 1 := scanned (by decide +kernel)

theorem all_zeroLine142 : Verified (Dots.closed ∘ signed) 142 1 := scanned (by decide +kernel)

theorem all_zeroLine143 : Verified (Dots.closed ∘ signed) 143 1 := scanned (by decide +kernel)

theorem all_zeroBlock136 : Verified (Dots.closed ∘ signed) 136 8 :=
  (@Verified.join (Dots.closed ∘ signed) 136 4 4
  (@Verified.join (Dots.closed ∘ signed) 136 2 2
  (@Verified.join (Dots.closed ∘ signed) 136 1 1
  all_zeroLine136
  all_zeroLine137)
  (@Verified.join (Dots.closed ∘ signed) 138 1 1
  all_zeroLine138
  all_zeroLine139))
  (@Verified.join (Dots.closed ∘ signed) 140 2 2
  (@Verified.join (Dots.closed ∘ signed) 140 1 1
  all_zeroLine140
  all_zeroLine141)
  (@Verified.join (Dots.closed ∘ signed) 142 1 1
  all_zeroLine142
  all_zeroLine143)))

end XY.Square.Layers.Both.Atlas.Start
