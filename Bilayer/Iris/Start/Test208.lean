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

theorem all_zeroLine208 : Verified (Dots.closed ∘ signed) 208 1 := scanned (by decide +kernel)

theorem all_zeroLine209 : Verified (Dots.closed ∘ signed) 209 1 := scanned (by decide +kernel)

theorem all_zeroLine210 : Verified (Dots.closed ∘ signed) 210 1 := scanned (by decide +kernel)

theorem all_zeroLine211 : Verified (Dots.closed ∘ signed) 211 1 := scanned (by decide +kernel)

theorem all_zeroLine212 : Verified (Dots.closed ∘ signed) 212 1 := scanned (by decide +kernel)

theorem all_zeroLine213 : Verified (Dots.closed ∘ signed) 213 1 := scanned (by decide +kernel)

theorem all_zeroLine214 : Verified (Dots.closed ∘ signed) 214 1 := scanned (by decide +kernel)

theorem all_zeroLine215 : Verified (Dots.closed ∘ signed) 215 1 := scanned (by decide +kernel)

theorem all_zeroBlock208 : Verified (Dots.closed ∘ signed) 208 8 :=
  (@Verified.join (Dots.closed ∘ signed) 208 4 4
  (@Verified.join (Dots.closed ∘ signed) 208 2 2
  (@Verified.join (Dots.closed ∘ signed) 208 1 1
  all_zeroLine208
  all_zeroLine209)
  (@Verified.join (Dots.closed ∘ signed) 210 1 1
  all_zeroLine210
  all_zeroLine211))
  (@Verified.join (Dots.closed ∘ signed) 212 2 2
  (@Verified.join (Dots.closed ∘ signed) 212 1 1
  all_zeroLine212
  all_zeroLine213)
  (@Verified.join (Dots.closed ∘ signed) 214 1 1
  all_zeroLine214
  all_zeroLine215)))

end XY.Square.Layers.Both.Atlas.Start
