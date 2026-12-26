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

theorem all_zeroLine216 : Verified (Dots.closed ∘ signed) 216 1 := scanned (by decide +kernel)

theorem all_zeroLine217 : Verified (Dots.closed ∘ signed) 217 1 := scanned (by decide +kernel)

theorem all_zeroLine218 : Verified (Dots.closed ∘ signed) 218 1 := scanned (by decide +kernel)

theorem all_zeroLine219 : Verified (Dots.closed ∘ signed) 219 1 := scanned (by decide +kernel)

theorem all_zeroLine220 : Verified (Dots.closed ∘ signed) 220 1 := scanned (by decide +kernel)

theorem all_zeroLine221 : Verified (Dots.closed ∘ signed) 221 1 := scanned (by decide +kernel)

theorem all_zeroLine222 : Verified (Dots.closed ∘ signed) 222 1 := scanned (by decide +kernel)

theorem all_zeroLine223 : Verified (Dots.closed ∘ signed) 223 1 := scanned (by decide +kernel)

theorem all_zeroBlock216 : Verified (Dots.closed ∘ signed) 216 8 :=
  (@Verified.join (Dots.closed ∘ signed) 216 4 4
  (@Verified.join (Dots.closed ∘ signed) 216 2 2
  (@Verified.join (Dots.closed ∘ signed) 216 1 1
  all_zeroLine216
  all_zeroLine217)
  (@Verified.join (Dots.closed ∘ signed) 218 1 1
  all_zeroLine218
  all_zeroLine219))
  (@Verified.join (Dots.closed ∘ signed) 220 2 2
  (@Verified.join (Dots.closed ∘ signed) 220 1 1
  all_zeroLine220
  all_zeroLine221)
  (@Verified.join (Dots.closed ∘ signed) 222 1 1
  all_zeroLine222
  all_zeroLine223)))

end XY.Square.Layers.Both.Atlas.Start
