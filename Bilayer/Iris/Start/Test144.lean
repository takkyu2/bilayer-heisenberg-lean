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

theorem all_zeroLine144 : Verified (Dots.closed ∘ signed) 144 1 := scanned (by decide +kernel)

theorem all_zeroLine145 : Verified (Dots.closed ∘ signed) 145 1 := scanned (by decide +kernel)

theorem all_zeroLine146 : Verified (Dots.closed ∘ signed) 146 1 := scanned (by decide +kernel)

theorem all_zeroLine147 : Verified (Dots.closed ∘ signed) 147 1 := scanned (by decide +kernel)

theorem all_zeroLine148 : Verified (Dots.closed ∘ signed) 148 1 := scanned (by decide +kernel)

theorem all_zeroLine149 : Verified (Dots.closed ∘ signed) 149 1 := scanned (by decide +kernel)

theorem all_zeroLine150 : Verified (Dots.closed ∘ signed) 150 1 := scanned (by decide +kernel)

theorem all_zeroLine151 : Verified (Dots.closed ∘ signed) 151 1 := scanned (by decide +kernel)

theorem all_zeroBlock144 : Verified (Dots.closed ∘ signed) 144 8 :=
  (@Verified.join (Dots.closed ∘ signed) 144 4 4
  (@Verified.join (Dots.closed ∘ signed) 144 2 2
  (@Verified.join (Dots.closed ∘ signed) 144 1 1
  all_zeroLine144
  all_zeroLine145)
  (@Verified.join (Dots.closed ∘ signed) 146 1 1
  all_zeroLine146
  all_zeroLine147))
  (@Verified.join (Dots.closed ∘ signed) 148 2 2
  (@Verified.join (Dots.closed ∘ signed) 148 1 1
  all_zeroLine148
  all_zeroLine149)
  (@Verified.join (Dots.closed ∘ signed) 150 1 1
  all_zeroLine150
  all_zeroLine151)))

end XY.Square.Layers.Both.Atlas.Start
