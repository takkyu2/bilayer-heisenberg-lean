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

theorem all_zeroLine112 : Verified (Dots.closed ∘ signed) 112 1 := scanned (by decide +kernel)

theorem all_zeroLine113 : Verified (Dots.closed ∘ signed) 113 1 := scanned (by decide +kernel)

theorem all_zeroLine114 : Verified (Dots.closed ∘ signed) 114 1 := scanned (by decide +kernel)

theorem all_zeroLine115 : Verified (Dots.closed ∘ signed) 115 1 := scanned (by decide +kernel)

theorem all_zeroLine116 : Verified (Dots.closed ∘ signed) 116 1 := scanned (by decide +kernel)

theorem all_zeroLine117 : Verified (Dots.closed ∘ signed) 117 1 := scanned (by decide +kernel)

theorem all_zeroLine118 : Verified (Dots.closed ∘ signed) 118 1 := scanned (by decide +kernel)

theorem all_zeroLine119 : Verified (Dots.closed ∘ signed) 119 1 := scanned (by decide +kernel)

theorem all_zeroBlock112 : Verified (Dots.closed ∘ signed) 112 8 :=
  (@Verified.join (Dots.closed ∘ signed) 112 4 4
  (@Verified.join (Dots.closed ∘ signed) 112 2 2
  (@Verified.join (Dots.closed ∘ signed) 112 1 1
  all_zeroLine112
  all_zeroLine113)
  (@Verified.join (Dots.closed ∘ signed) 114 1 1
  all_zeroLine114
  all_zeroLine115))
  (@Verified.join (Dots.closed ∘ signed) 116 2 2
  (@Verified.join (Dots.closed ∘ signed) 116 1 1
  all_zeroLine116
  all_zeroLine117)
  (@Verified.join (Dots.closed ∘ signed) 118 1 1
  all_zeroLine118
  all_zeroLine119)))

end XY.Square.Layers.Both.Atlas.Start
