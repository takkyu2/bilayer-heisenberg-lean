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

theorem all_zeroLine120 : Verified (Dots.closed ∘ signed) 120 1 := scanned (by decide +kernel)

theorem all_zeroLine121 : Verified (Dots.closed ∘ signed) 121 1 := scanned (by decide +kernel)

theorem all_zeroLine122 : Verified (Dots.closed ∘ signed) 122 1 := scanned (by decide +kernel)

theorem all_zeroLine123 : Verified (Dots.closed ∘ signed) 123 1 := scanned (by decide +kernel)

theorem all_zeroLine124 : Verified (Dots.closed ∘ signed) 124 1 := scanned (by decide +kernel)

theorem all_zeroLine125 : Verified (Dots.closed ∘ signed) 125 1 := scanned (by decide +kernel)

theorem all_zeroLine126 : Verified (Dots.closed ∘ signed) 126 1 := scanned (by decide +kernel)

theorem all_zeroLine127 : Verified (Dots.closed ∘ signed) 127 1 := scanned (by decide +kernel)

theorem all_zeroBlock120 : Verified (Dots.closed ∘ signed) 120 8 :=
  (@Verified.join (Dots.closed ∘ signed) 120 4 4
  (@Verified.join (Dots.closed ∘ signed) 120 2 2
  (@Verified.join (Dots.closed ∘ signed) 120 1 1
  all_zeroLine120
  all_zeroLine121)
  (@Verified.join (Dots.closed ∘ signed) 122 1 1
  all_zeroLine122
  all_zeroLine123))
  (@Verified.join (Dots.closed ∘ signed) 124 2 2
  (@Verified.join (Dots.closed ∘ signed) 124 1 1
  all_zeroLine124
  all_zeroLine125)
  (@Verified.join (Dots.closed ∘ signed) 126 1 1
  all_zeroLine126
  all_zeroLine127)))

end XY.Square.Layers.Both.Atlas.Start
