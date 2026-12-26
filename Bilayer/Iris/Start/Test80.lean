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

theorem all_zeroLine80 : Verified (Dots.closed ∘ signed) 80 1 := scanned (by decide +kernel)

theorem all_zeroLine81 : Verified (Dots.closed ∘ signed) 81 1 := scanned (by decide +kernel)

theorem all_zeroLine82 : Verified (Dots.closed ∘ signed) 82 1 := scanned (by decide +kernel)

theorem all_zeroLine83 : Verified (Dots.closed ∘ signed) 83 1 := scanned (by decide +kernel)

theorem all_zeroLine84 : Verified (Dots.closed ∘ signed) 84 1 := scanned (by decide +kernel)

theorem all_zeroLine85 : Verified (Dots.closed ∘ signed) 85 1 := scanned (by decide +kernel)

theorem all_zeroLine86 : Verified (Dots.closed ∘ signed) 86 1 := scanned (by decide +kernel)

theorem all_zeroLine87 : Verified (Dots.closed ∘ signed) 87 1 := scanned (by decide +kernel)

theorem all_zeroBlock80 : Verified (Dots.closed ∘ signed) 80 8 :=
  (@Verified.join (Dots.closed ∘ signed) 80 4 4
  (@Verified.join (Dots.closed ∘ signed) 80 2 2
  (@Verified.join (Dots.closed ∘ signed) 80 1 1
  all_zeroLine80
  all_zeroLine81)
  (@Verified.join (Dots.closed ∘ signed) 82 1 1
  all_zeroLine82
  all_zeroLine83))
  (@Verified.join (Dots.closed ∘ signed) 84 2 2
  (@Verified.join (Dots.closed ∘ signed) 84 1 1
  all_zeroLine84
  all_zeroLine85)
  (@Verified.join (Dots.closed ∘ signed) 86 1 1
  all_zeroLine86
  all_zeroLine87)))

end XY.Square.Layers.Both.Atlas.Start
