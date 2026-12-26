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

theorem all_zeroLine184 : Verified (Dots.closed ∘ signed) 184 1 := scanned (by decide +kernel)

theorem all_zeroLine185 : Verified (Dots.closed ∘ signed) 185 1 := scanned (by decide +kernel)

theorem all_zeroLine186 : Verified (Dots.closed ∘ signed) 186 1 := scanned (by decide +kernel)

theorem all_zeroLine187 : Verified (Dots.closed ∘ signed) 187 1 := scanned (by decide +kernel)

theorem all_zeroLine188 : Verified (Dots.closed ∘ signed) 188 1 := scanned (by decide +kernel)

theorem all_zeroLine189 : Verified (Dots.closed ∘ signed) 189 1 := scanned (by decide +kernel)

theorem all_zeroLine190 : Verified (Dots.closed ∘ signed) 190 1 := scanned (by decide +kernel)

theorem all_zeroLine191 : Verified (Dots.closed ∘ signed) 191 1 := scanned (by decide +kernel)

theorem all_zeroBlock184 : Verified (Dots.closed ∘ signed) 184 8 :=
  (@Verified.join (Dots.closed ∘ signed) 184 4 4
  (@Verified.join (Dots.closed ∘ signed) 184 2 2
  (@Verified.join (Dots.closed ∘ signed) 184 1 1
  all_zeroLine184
  all_zeroLine185)
  (@Verified.join (Dots.closed ∘ signed) 186 1 1
  all_zeroLine186
  all_zeroLine187))
  (@Verified.join (Dots.closed ∘ signed) 188 2 2
  (@Verified.join (Dots.closed ∘ signed) 188 1 1
  all_zeroLine188
  all_zeroLine189)
  (@Verified.join (Dots.closed ∘ signed) 190 1 1
  all_zeroLine190
  all_zeroLine191)))

end XY.Square.Layers.Both.Atlas.Start
