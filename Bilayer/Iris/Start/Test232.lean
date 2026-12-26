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

theorem all_zeroLine232 : Verified (Dots.closed ∘ signed) 232 1 := scanned (by decide +kernel)

theorem all_zeroLine233 : Verified (Dots.closed ∘ signed) 233 1 := scanned (by decide +kernel)

theorem all_zeroLine234 : Verified (Dots.closed ∘ signed) 234 1 := scanned (by decide +kernel)

theorem all_zeroLine235 : Verified (Dots.closed ∘ signed) 235 1 := scanned (by decide +kernel)

theorem all_zeroLine236 : Verified (Dots.closed ∘ signed) 236 1 := scanned (by decide +kernel)

theorem all_zeroLine237 : Verified (Dots.closed ∘ signed) 237 1 := scanned (by decide +kernel)

theorem all_zeroLine238 : Verified (Dots.closed ∘ signed) 238 1 := scanned (by decide +kernel)

theorem all_zeroLine239 : Verified (Dots.closed ∘ signed) 239 1 := scanned (by decide +kernel)

theorem all_zeroBlock232 : Verified (Dots.closed ∘ signed) 232 8 :=
  (@Verified.join (Dots.closed ∘ signed) 232 4 4
  (@Verified.join (Dots.closed ∘ signed) 232 2 2
  (@Verified.join (Dots.closed ∘ signed) 232 1 1
  all_zeroLine232
  all_zeroLine233)
  (@Verified.join (Dots.closed ∘ signed) 234 1 1
  all_zeroLine234
  all_zeroLine235))
  (@Verified.join (Dots.closed ∘ signed) 236 2 2
  (@Verified.join (Dots.closed ∘ signed) 236 1 1
  all_zeroLine236
  all_zeroLine237)
  (@Verified.join (Dots.closed ∘ signed) 238 1 1
  all_zeroLine238
  all_zeroLine239)))

end XY.Square.Layers.Both.Atlas.Start
