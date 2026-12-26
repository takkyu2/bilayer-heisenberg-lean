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

theorem all_zeroLine248 : Verified (Dots.closed ∘ signed) 248 1 := scanned (by decide +kernel)

theorem all_zeroLine249 : Verified (Dots.closed ∘ signed) 249 1 := scanned (by decide +kernel)

theorem all_zeroLine250 : Verified (Dots.closed ∘ signed) 250 1 := scanned (by decide +kernel)

theorem all_zeroLine251 : Verified (Dots.closed ∘ signed) 251 1 := scanned (by decide +kernel)

theorem all_zeroLine252 : Verified (Dots.closed ∘ signed) 252 1 := scanned (by decide +kernel)

theorem all_zeroLine253 : Verified (Dots.closed ∘ signed) 253 1 := scanned (by decide +kernel)

theorem all_zeroLine254 : Verified (Dots.closed ∘ signed) 254 1 := scanned (by decide +kernel)

theorem all_zeroLine255 : Verified (Dots.closed ∘ signed) 255 1 := scanned (by decide +kernel)

theorem all_zeroBlock248 : Verified (Dots.closed ∘ signed) 248 8 :=
  (@Verified.join (Dots.closed ∘ signed) 248 4 4
  (@Verified.join (Dots.closed ∘ signed) 248 2 2
  (@Verified.join (Dots.closed ∘ signed) 248 1 1
  all_zeroLine248
  all_zeroLine249)
  (@Verified.join (Dots.closed ∘ signed) 250 1 1
  all_zeroLine250
  all_zeroLine251))
  (@Verified.join (Dots.closed ∘ signed) 252 2 2
  (@Verified.join (Dots.closed ∘ signed) 252 1 1
  all_zeroLine252
  all_zeroLine253)
  (@Verified.join (Dots.closed ∘ signed) 254 1 1
  all_zeroLine254
  all_zeroLine255)))

end XY.Square.Layers.Both.Atlas.Start
