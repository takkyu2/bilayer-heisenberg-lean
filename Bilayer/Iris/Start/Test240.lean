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

theorem all_zeroLine240 : Verified (Dots.closed ∘ signed) 240 1 := scanned (by decide +kernel)

theorem all_zeroLine241 : Verified (Dots.closed ∘ signed) 241 1 := scanned (by decide +kernel)

theorem all_zeroLine242 : Verified (Dots.closed ∘ signed) 242 1 := scanned (by decide +kernel)

theorem all_zeroLine243 : Verified (Dots.closed ∘ signed) 243 1 := scanned (by decide +kernel)

theorem all_zeroLine244 : Verified (Dots.closed ∘ signed) 244 1 := scanned (by decide +kernel)

theorem all_zeroLine245 : Verified (Dots.closed ∘ signed) 245 1 := scanned (by decide +kernel)

theorem all_zeroLine246 : Verified (Dots.closed ∘ signed) 246 1 := scanned (by decide +kernel)

theorem all_zeroLine247 : Verified (Dots.closed ∘ signed) 247 1 := scanned (by decide +kernel)

theorem all_zeroBlock240 : Verified (Dots.closed ∘ signed) 240 8 :=
  (@Verified.join (Dots.closed ∘ signed) 240 4 4
  (@Verified.join (Dots.closed ∘ signed) 240 2 2
  (@Verified.join (Dots.closed ∘ signed) 240 1 1
  all_zeroLine240
  all_zeroLine241)
  (@Verified.join (Dots.closed ∘ signed) 242 1 1
  all_zeroLine242
  all_zeroLine243))
  (@Verified.join (Dots.closed ∘ signed) 244 2 2
  (@Verified.join (Dots.closed ∘ signed) 244 1 1
  all_zeroLine244
  all_zeroLine245)
  (@Verified.join (Dots.closed ∘ signed) 246 1 1
  all_zeroLine246
  all_zeroLine247)))

end XY.Square.Layers.Both.Atlas.Start
