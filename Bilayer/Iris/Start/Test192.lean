module

public import Bilayer.Iris.Start.Sum
public import Bilayer.Iris.Tally.LeftK199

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

theorem all_zeroLine192 : Verified (Dots.closed ∘ signed) 192 1 := scanned (by decide +kernel)

theorem all_zeroLine193 : Verified (Dots.closed ∘ signed) 193 1 := scanned (by decide +kernel)

theorem all_zeroLine194 : Verified (Dots.closed ∘ signed) 194 1 := scanned (by decide +kernel)

theorem all_zeroLine195 : Verified (Dots.closed ∘ signed) 195 1 := scanned (by decide +kernel)

theorem all_zeroLine196 : Verified (Dots.closed ∘ signed) 196 1 := scanned (by decide +kernel)

theorem all_zeroLine197 : Verified (Dots.closed ∘ signed) 197 1 := scanned (by decide +kernel)

theorem all_zeroLine198 : Verified (Dots.closed ∘ signed) 198 1 := scanned (by decide +kernel)

theorem all_zeroLine199 : Verified (Dots.closed ∘ signed) 199 1 := first_cached (p:=spread Sheet.Trace.basis0) (z:=Station.left) (r:=residual) Tally.atLeftK199 (by decide +kernel)

theorem all_zeroBlock192 : Verified (Dots.closed ∘ signed) 192 8 :=
  (@Verified.join (Dots.closed ∘ signed) 192 4 4
  (@Verified.join (Dots.closed ∘ signed) 192 2 2
  (@Verified.join (Dots.closed ∘ signed) 192 1 1
  all_zeroLine192
  all_zeroLine193)
  (@Verified.join (Dots.closed ∘ signed) 194 1 1
  all_zeroLine194
  all_zeroLine195))
  (@Verified.join (Dots.closed ∘ signed) 196 2 2
  (@Verified.join (Dots.closed ∘ signed) 196 1 1
  all_zeroLine196
  all_zeroLine197)
  (@Verified.join (Dots.closed ∘ signed) 198 1 1
  all_zeroLine198
  all_zeroLine199)))

end XY.Square.Layers.Both.Atlas.Start
