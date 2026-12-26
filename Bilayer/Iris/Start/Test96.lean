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

theorem all_zeroLine96 : Verified (Dots.closed ∘ signed) 96 1 := scanned (by decide +kernel)

theorem all_zeroLine97 : Verified (Dots.closed ∘ signed) 97 1 := scanned (by decide +kernel)

theorem all_zeroLine98 : Verified (Dots.closed ∘ signed) 98 1 := scanned (by decide +kernel)

theorem all_zeroLine99 : Verified (Dots.closed ∘ signed) 99 1 := scanned (by decide +kernel)

theorem all_zeroLine100 : Verified (Dots.closed ∘ signed) 100 1 := scanned (by decide +kernel)

theorem all_zeroLine101 : Verified (Dots.closed ∘ signed) 101 1 := scanned (by decide +kernel)

theorem all_zeroLine102 : Verified (Dots.closed ∘ signed) 102 1 := scanned (by decide +kernel)

theorem all_zeroLine103 : Verified (Dots.closed ∘ signed) 103 1 := scanned (by decide +kernel)

theorem all_zeroBlock96 : Verified (Dots.closed ∘ signed) 96 8 :=
  (@Verified.join (Dots.closed ∘ signed) 96 4 4
  (@Verified.join (Dots.closed ∘ signed) 96 2 2
  (@Verified.join (Dots.closed ∘ signed) 96 1 1
  all_zeroLine96
  all_zeroLine97)
  (@Verified.join (Dots.closed ∘ signed) 98 1 1
  all_zeroLine98
  all_zeroLine99))
  (@Verified.join (Dots.closed ∘ signed) 100 2 2
  (@Verified.join (Dots.closed ∘ signed) 100 1 1
  all_zeroLine100
  all_zeroLine101)
  (@Verified.join (Dots.closed ∘ signed) 102 1 1
  all_zeroLine102
  all_zeroLine103)))

end XY.Square.Layers.Both.Atlas.Start
