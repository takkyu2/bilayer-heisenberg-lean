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

theorem all_zeroLine256 : Verified (Dots.closed ∘ signed) 256 1 := scanned (by decide +kernel)

theorem all_zeroLine257 : Verified (Dots.closed ∘ signed) 257 1 := scanned (by decide +kernel)

theorem all_zeroLine258 : Verified (Dots.closed ∘ signed) 258 1 := scanned (by decide +kernel)

theorem all_zeroLine259 : Verified (Dots.closed ∘ signed) 259 1 := scanned (by decide +kernel)

theorem all_zeroLine260 : Verified (Dots.closed ∘ signed) 260 1 := scanned (by decide +kernel)

theorem all_zeroLine261 : Verified (Dots.closed ∘ signed) 261 1 := scanned (by decide +kernel)

theorem all_zeroLine262 : Verified (Dots.closed ∘ signed) 262 1 := scanned (by decide +kernel)

theorem all_zeroLine263 : Verified (Dots.closed ∘ signed) 263 1 := scanned (by decide +kernel)

theorem all_zeroBlock256 : Verified (Dots.closed ∘ signed) 256 8 :=
  (@Verified.join (Dots.closed ∘ signed) 256 4 4
  (@Verified.join (Dots.closed ∘ signed) 256 2 2
  (@Verified.join (Dots.closed ∘ signed) 256 1 1
  all_zeroLine256
  all_zeroLine257)
  (@Verified.join (Dots.closed ∘ signed) 258 1 1
  all_zeroLine258
  all_zeroLine259))
  (@Verified.join (Dots.closed ∘ signed) 260 2 2
  (@Verified.join (Dots.closed ∘ signed) 260 1 1
  all_zeroLine260
  all_zeroLine261)
  (@Verified.join (Dots.closed ∘ signed) 262 1 1
  all_zeroLine262
  all_zeroLine263)))

end XY.Square.Layers.Both.Atlas.Start
