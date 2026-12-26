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

theorem all_zeroLine48 : Verified (Dots.closed ∘ signed) 48 1 := scanned (by decide +kernel)

theorem all_zeroLine49 : Verified (Dots.closed ∘ signed) 49 1 := scanned (by decide +kernel)

theorem all_zeroLine50 : Verified (Dots.closed ∘ signed) 50 1 := scanned (by decide +kernel)

theorem all_zeroLine51 : Verified (Dots.closed ∘ signed) 51 1 := scanned (by decide +kernel)

theorem all_zeroLine52 : Verified (Dots.closed ∘ signed) 52 1 := scanned (by decide +kernel)

theorem all_zeroLine53 : Verified (Dots.closed ∘ signed) 53 1 := scanned (by decide +kernel)

theorem all_zeroLine54 : Verified (Dots.closed ∘ signed) 54 1 := scanned (by decide +kernel)

theorem all_zeroLine55 : Verified (Dots.closed ∘ signed) 55 1 := scanned (by decide +kernel)

theorem all_zeroBlock48 : Verified (Dots.closed ∘ signed) 48 8 :=
  (@Verified.join (Dots.closed ∘ signed) 48 4 4
  (@Verified.join (Dots.closed ∘ signed) 48 2 2
  (@Verified.join (Dots.closed ∘ signed) 48 1 1
  all_zeroLine48
  all_zeroLine49)
  (@Verified.join (Dots.closed ∘ signed) 50 1 1
  all_zeroLine50
  all_zeroLine51))
  (@Verified.join (Dots.closed ∘ signed) 52 2 2
  (@Verified.join (Dots.closed ∘ signed) 52 1 1
  all_zeroLine52
  all_zeroLine53)
  (@Verified.join (Dots.closed ∘ signed) 54 1 1
  all_zeroLine54
  all_zeroLine55)))

end XY.Square.Layers.Both.Atlas.Start
