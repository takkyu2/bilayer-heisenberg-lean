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

theorem all_zeroLine8 : Verified (Dots.closed ∘ signed) 8 1 := scanned (by decide +kernel)

theorem all_zeroLine9 : Verified (Dots.closed ∘ signed) 9 1 := scanned (by decide +kernel)

theorem all_zeroLine10 : Verified (Dots.closed ∘ signed) 10 1 := scanned (by decide +kernel)

theorem all_zeroLine11 : Verified (Dots.closed ∘ signed) 11 1 := scanned (by decide +kernel)

theorem all_zeroLine12 : Verified (Dots.closed ∘ signed) 12 1 := scanned (by decide +kernel)

theorem all_zeroLine13 : Verified (Dots.closed ∘ signed) 13 1 := scanned (by decide +kernel)

theorem all_zeroLine14 : Verified (Dots.closed ∘ signed) 14 1 := scanned (by decide +kernel)

theorem all_zeroLine15 : Verified (Dots.closed ∘ signed) 15 1 := scanned (by decide +kernel)

theorem all_zeroBlock8 : Verified (Dots.closed ∘ signed) 8 8 :=
  (@Verified.join (Dots.closed ∘ signed) 8 4 4
  (@Verified.join (Dots.closed ∘ signed) 8 2 2
  (@Verified.join (Dots.closed ∘ signed) 8 1 1
  all_zeroLine8
  all_zeroLine9)
  (@Verified.join (Dots.closed ∘ signed) 10 1 1
  all_zeroLine10
  all_zeroLine11))
  (@Verified.join (Dots.closed ∘ signed) 12 2 2
  (@Verified.join (Dots.closed ∘ signed) 12 1 1
  all_zeroLine12
  all_zeroLine13)
  (@Verified.join (Dots.closed ∘ signed) 14 1 1
  all_zeroLine14
  all_zeroLine15)))

end XY.Square.Layers.Both.Atlas.Start
