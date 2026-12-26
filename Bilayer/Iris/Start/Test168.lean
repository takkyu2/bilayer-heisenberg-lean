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

theorem all_zeroLine168 : Verified (Dots.closed ∘ signed) 168 1 := scanned (by decide +kernel)

theorem all_zeroLine169 : Verified (Dots.closed ∘ signed) 169 1 := scanned (by decide +kernel)

theorem all_zeroLine170 : Verified (Dots.closed ∘ signed) 170 1 := scanned (by decide +kernel)

theorem all_zeroLine171 : Verified (Dots.closed ∘ signed) 171 1 := scanned (by decide +kernel)

theorem all_zeroLine172 : Verified (Dots.closed ∘ signed) 172 1 := scanned (by decide +kernel)

theorem all_zeroLine173 : Verified (Dots.closed ∘ signed) 173 1 := scanned (by decide +kernel)

theorem all_zeroLine174 : Verified (Dots.closed ∘ signed) 174 1 := scanned (by decide +kernel)

theorem all_zeroLine175 : Verified (Dots.closed ∘ signed) 175 1 := scanned (by decide +kernel)

theorem all_zeroBlock168 : Verified (Dots.closed ∘ signed) 168 8 :=
  (@Verified.join (Dots.closed ∘ signed) 168 4 4
  (@Verified.join (Dots.closed ∘ signed) 168 2 2
  (@Verified.join (Dots.closed ∘ signed) 168 1 1
  all_zeroLine168
  all_zeroLine169)
  (@Verified.join (Dots.closed ∘ signed) 170 1 1
  all_zeroLine170
  all_zeroLine171))
  (@Verified.join (Dots.closed ∘ signed) 172 2 2
  (@Verified.join (Dots.closed ∘ signed) 172 1 1
  all_zeroLine172
  all_zeroLine173)
  (@Verified.join (Dots.closed ∘ signed) 174 1 1
  all_zeroLine174
  all_zeroLine175)))

end XY.Square.Layers.Both.Atlas.Start
