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

theorem all_zeroLine56 : Verified (Dots.closed ∘ signed) 56 1 := scanned (by decide +kernel)

theorem all_zeroLine57 : Verified (Dots.closed ∘ signed) 57 1 := scanned (by decide +kernel)

theorem all_zeroLine58 : Verified (Dots.closed ∘ signed) 58 1 := scanned (by decide +kernel)

theorem all_zeroLine59 : Verified (Dots.closed ∘ signed) 59 1 := scanned (by decide +kernel)

theorem all_zeroLine60 : Verified (Dots.closed ∘ signed) 60 1 := scanned (by decide +kernel)

theorem all_zeroLine61 : Verified (Dots.closed ∘ signed) 61 1 := scanned (by decide +kernel)

theorem all_zeroLine62 : Verified (Dots.closed ∘ signed) 62 1 := scanned (by decide +kernel)

theorem all_zeroLine63 : Verified (Dots.closed ∘ signed) 63 1 := scanned (by decide +kernel)

theorem all_zeroBlock56 : Verified (Dots.closed ∘ signed) 56 8 :=
  (@Verified.join (Dots.closed ∘ signed) 56 4 4
  (@Verified.join (Dots.closed ∘ signed) 56 2 2
  (@Verified.join (Dots.closed ∘ signed) 56 1 1
  all_zeroLine56
  all_zeroLine57)
  (@Verified.join (Dots.closed ∘ signed) 58 1 1
  all_zeroLine58
  all_zeroLine59))
  (@Verified.join (Dots.closed ∘ signed) 60 2 2
  (@Verified.join (Dots.closed ∘ signed) 60 1 1
  all_zeroLine60
  all_zeroLine61)
  (@Verified.join (Dots.closed ∘ signed) 62 1 1
  all_zeroLine62
  all_zeroLine63)))

end XY.Square.Layers.Both.Atlas.Start
