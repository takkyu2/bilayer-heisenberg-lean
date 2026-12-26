module

public import Bilayer.Iris.End.Sum
public import Bilayer.Iris.Tally.RightK200
public import Bilayer.Iris.Tally.MixK200
public import Bilayer.Iris.Tally.RightK201
public import Bilayer.Iris.Tally.MixK201

/- Generated with scripts.iris_balance and scripts.iris_receipt. -/
@[expose] public section
noncomputable section
namespace XY.Square.Layers.Both.Atlas.End
open Dots (Verified scanned Index)
open Dots.Atlas (rates Pages spread sumNat)

set_option Elab.async false
set_option maxHeartbeats 200000000
set_option maxRecDepth 60000
set_option linter.style.longLine false

theorem all_zeroLine200 : Verified (Dots.closed ∘ signed) 200 1 := last_cached (p:=spread Sheet.Trace.basis0) (q:=spread Sheet.Trace.basis1) (r:=spread Sheet.Trace.basis2) (s:=spread Sheet.Trace.basis3) (t:=spread Sheet.Trace.basis4) (u:=spread Sheet.Trace.basis5)
    (z:=Station.right) (d:=residual) Tally.atRightK200 Tally.atMixK200 (by decide +kernel)

theorem all_zeroLine201 : Verified (Dots.closed ∘ signed) 201 1 := last_cached (p:=spread Sheet.Trace.basis0) (q:=spread Sheet.Trace.basis1) (r:=spread Sheet.Trace.basis2) (s:=spread Sheet.Trace.basis3) (t:=spread Sheet.Trace.basis4) (u:=spread Sheet.Trace.basis5)
    (z:=Station.right) (d:=residual) Tally.atRightK201 Tally.atMixK201 (by decide +kernel)

theorem all_zeroLine202 : Verified (Dots.closed ∘ signed) 202 1 := scanned (by decide +kernel)

theorem all_zeroLine203 : Verified (Dots.closed ∘ signed) 203 1 := scanned (by decide +kernel)

theorem all_zeroLine204 : Verified (Dots.closed ∘ signed) 204 1 := scanned (by decide +kernel)

theorem all_zeroLine205 : Verified (Dots.closed ∘ signed) 205 1 := scanned (by decide +kernel)

theorem all_zeroLine206 : Verified (Dots.closed ∘ signed) 206 1 := scanned (by decide +kernel)

theorem all_zeroLine207 : Verified (Dots.closed ∘ signed) 207 1 := scanned (by decide +kernel)

theorem all_zeroBlock200 : Verified (Dots.closed ∘ signed) 200 8 :=
  (@Verified.join (Dots.closed ∘ signed) 200 4 4
  (@Verified.join (Dots.closed ∘ signed) 200 2 2
  (@Verified.join (Dots.closed ∘ signed) 200 1 1
  all_zeroLine200
  all_zeroLine201)
  (@Verified.join (Dots.closed ∘ signed) 202 1 1
  all_zeroLine202
  all_zeroLine203))
  (@Verified.join (Dots.closed ∘ signed) 204 2 2
  (@Verified.join (Dots.closed ∘ signed) 204 1 1
  all_zeroLine204
  all_zeroLine205)
  (@Verified.join (Dots.closed ∘ signed) 206 1 1
  all_zeroLine206
  all_zeroLine207)))

end XY.Square.Layers.Both.Atlas.End
