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

theorem all_zeroLine176 : Verified (Dots.closed ∘ signed) 176 1 := scanned (by decide +kernel)

theorem all_zeroLine177 : Verified (Dots.closed ∘ signed) 177 1 := scanned (by decide +kernel)

theorem all_zeroLine178 : Verified (Dots.closed ∘ signed) 178 1 := scanned (by decide +kernel)

theorem all_zeroLine179 : Verified (Dots.closed ∘ signed) 179 1 := scanned (by decide +kernel)

theorem all_zeroLine180 : Verified (Dots.closed ∘ signed) 180 1 := scanned (by decide +kernel)

theorem all_zeroLine181 : Verified (Dots.closed ∘ signed) 181 1 := scanned (by decide +kernel)

theorem all_zeroLine182 : Verified (Dots.closed ∘ signed) 182 1 := scanned (by decide +kernel)

theorem all_zeroLine183 : Verified (Dots.closed ∘ signed) 183 1 := scanned (by decide +kernel)

theorem all_zeroBlock176 : Verified (Dots.closed ∘ signed) 176 8 :=
  (@Verified.join (Dots.closed ∘ signed) 176 4 4
  (@Verified.join (Dots.closed ∘ signed) 176 2 2
  (@Verified.join (Dots.closed ∘ signed) 176 1 1
  all_zeroLine176
  all_zeroLine177)
  (@Verified.join (Dots.closed ∘ signed) 178 1 1
  all_zeroLine178
  all_zeroLine179))
  (@Verified.join (Dots.closed ∘ signed) 180 2 2
  (@Verified.join (Dots.closed ∘ signed) 180 1 1
  all_zeroLine180
  all_zeroLine181)
  (@Verified.join (Dots.closed ∘ signed) 182 1 1
  all_zeroLine182
  all_zeroLine183)))

end XY.Square.Layers.Both.Atlas.Start
