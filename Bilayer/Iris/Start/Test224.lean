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

theorem all_zeroLine224 : Verified (Dots.closed ∘ signed) 224 1 := scanned (by decide +kernel)

theorem all_zeroLine225 : Verified (Dots.closed ∘ signed) 225 1 := scanned (by decide +kernel)

theorem all_zeroLine226 : Verified (Dots.closed ∘ signed) 226 1 := scanned (by decide +kernel)

theorem all_zeroLine227 : Verified (Dots.closed ∘ signed) 227 1 := scanned (by decide +kernel)

theorem all_zeroLine228 : Verified (Dots.closed ∘ signed) 228 1 := scanned (by decide +kernel)

theorem all_zeroLine229 : Verified (Dots.closed ∘ signed) 229 1 := scanned (by decide +kernel)

theorem all_zeroLine230 : Verified (Dots.closed ∘ signed) 230 1 := scanned (by decide +kernel)

theorem all_zeroLine231 : Verified (Dots.closed ∘ signed) 231 1 := scanned (by decide +kernel)

theorem all_zeroBlock224 : Verified (Dots.closed ∘ signed) 224 8 :=
  (@Verified.join (Dots.closed ∘ signed) 224 4 4
  (@Verified.join (Dots.closed ∘ signed) 224 2 2
  (@Verified.join (Dots.closed ∘ signed) 224 1 1
  all_zeroLine224
  all_zeroLine225)
  (@Verified.join (Dots.closed ∘ signed) 226 1 1
  all_zeroLine226
  all_zeroLine227))
  (@Verified.join (Dots.closed ∘ signed) 228 2 2
  (@Verified.join (Dots.closed ∘ signed) 228 1 1
  all_zeroLine228
  all_zeroLine229)
  (@Verified.join (Dots.closed ∘ signed) 230 1 1
  all_zeroLine230
  all_zeroLine231)))

end XY.Square.Layers.Both.Atlas.Start
