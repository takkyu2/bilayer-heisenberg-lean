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

theorem all_zeroLine72 : Verified (Dots.closed ∘ signed) 72 1 := scanned (by decide +kernel)

theorem all_zeroLine73 : Verified (Dots.closed ∘ signed) 73 1 := scanned (by decide +kernel)

theorem all_zeroLine74 : Verified (Dots.closed ∘ signed) 74 1 := scanned (by decide +kernel)

theorem all_zeroLine75 : Verified (Dots.closed ∘ signed) 75 1 := scanned (by decide +kernel)

theorem all_zeroLine76 : Verified (Dots.closed ∘ signed) 76 1 := scanned (by decide +kernel)

theorem all_zeroLine77 : Verified (Dots.closed ∘ signed) 77 1 := scanned (by decide +kernel)

theorem all_zeroLine78 : Verified (Dots.closed ∘ signed) 78 1 := scanned (by decide +kernel)

theorem all_zeroLine79 : Verified (Dots.closed ∘ signed) 79 1 := scanned (by decide +kernel)

theorem all_zeroBlock72 : Verified (Dots.closed ∘ signed) 72 8 :=
  (@Verified.join (Dots.closed ∘ signed) 72 4 4
  (@Verified.join (Dots.closed ∘ signed) 72 2 2
  (@Verified.join (Dots.closed ∘ signed) 72 1 1
  all_zeroLine72
  all_zeroLine73)
  (@Verified.join (Dots.closed ∘ signed) 74 1 1
  all_zeroLine74
  all_zeroLine75))
  (@Verified.join (Dots.closed ∘ signed) 76 2 2
  (@Verified.join (Dots.closed ∘ signed) 76 1 1
  all_zeroLine76
  all_zeroLine77)
  (@Verified.join (Dots.closed ∘ signed) 78 1 1
  all_zeroLine78
  all_zeroLine79)))

end XY.Square.Layers.Both.Atlas.Start
