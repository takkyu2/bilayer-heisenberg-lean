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

theorem all_zeroLine152 : Verified (Dots.closed ∘ signed) 152 1 := scanned (by decide +kernel)

theorem all_zeroLine153 : Verified (Dots.closed ∘ signed) 153 1 := scanned (by decide +kernel)

theorem all_zeroLine154 : Verified (Dots.closed ∘ signed) 154 1 := scanned (by decide +kernel)

theorem all_zeroLine155 : Verified (Dots.closed ∘ signed) 155 1 := scanned (by decide +kernel)

theorem all_zeroLine156 : Verified (Dots.closed ∘ signed) 156 1 := scanned (by decide +kernel)

theorem all_zeroLine157 : Verified (Dots.closed ∘ signed) 157 1 := scanned (by decide +kernel)

theorem all_zeroLine158 : Verified (Dots.closed ∘ signed) 158 1 := scanned (by decide +kernel)

theorem all_zeroLine159 : Verified (Dots.closed ∘ signed) 159 1 := scanned (by decide +kernel)

theorem all_zeroBlock152 : Verified (Dots.closed ∘ signed) 152 8 :=
  (@Verified.join (Dots.closed ∘ signed) 152 4 4
  (@Verified.join (Dots.closed ∘ signed) 152 2 2
  (@Verified.join (Dots.closed ∘ signed) 152 1 1
  all_zeroLine152
  all_zeroLine153)
  (@Verified.join (Dots.closed ∘ signed) 154 1 1
  all_zeroLine154
  all_zeroLine155))
  (@Verified.join (Dots.closed ∘ signed) 156 2 2
  (@Verified.join (Dots.closed ∘ signed) 156 1 1
  all_zeroLine156
  all_zeroLine157)
  (@Verified.join (Dots.closed ∘ signed) 158 1 1
  all_zeroLine158
  all_zeroLine159)))

end XY.Square.Layers.Both.Atlas.Start
