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

theorem all_zeroLine160 : Verified (Dots.closed ∘ signed) 160 1 := scanned (by decide +kernel)

theorem all_zeroLine161 : Verified (Dots.closed ∘ signed) 161 1 := scanned (by decide +kernel)

theorem all_zeroLine162 : Verified (Dots.closed ∘ signed) 162 1 := scanned (by decide +kernel)

theorem all_zeroLine163 : Verified (Dots.closed ∘ signed) 163 1 := scanned (by decide +kernel)

theorem all_zeroLine164 : Verified (Dots.closed ∘ signed) 164 1 := scanned (by decide +kernel)

theorem all_zeroLine165 : Verified (Dots.closed ∘ signed) 165 1 := scanned (by decide +kernel)

theorem all_zeroLine166 : Verified (Dots.closed ∘ signed) 166 1 := scanned (by decide +kernel)

theorem all_zeroLine167 : Verified (Dots.closed ∘ signed) 167 1 := scanned (by decide +kernel)

theorem all_zeroBlock160 : Verified (Dots.closed ∘ signed) 160 8 :=
  (@Verified.join (Dots.closed ∘ signed) 160 4 4
  (@Verified.join (Dots.closed ∘ signed) 160 2 2
  (@Verified.join (Dots.closed ∘ signed) 160 1 1
  all_zeroLine160
  all_zeroLine161)
  (@Verified.join (Dots.closed ∘ signed) 162 1 1
  all_zeroLine162
  all_zeroLine163))
  (@Verified.join (Dots.closed ∘ signed) 164 2 2
  (@Verified.join (Dots.closed ∘ signed) 164 1 1
  all_zeroLine164
  all_zeroLine165)
  (@Verified.join (Dots.closed ∘ signed) 166 1 1
  all_zeroLine166
  all_zeroLine167)))

end XY.Square.Layers.Both.Atlas.Start
