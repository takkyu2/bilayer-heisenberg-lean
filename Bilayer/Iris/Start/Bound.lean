module

public import Bilayer.Iris.Start.Fee0
public import Bilayer.Iris.Start.Fee16
public import Bilayer.Iris.Start.Fee32
public import Bilayer.Iris.Start.Fee48
public import Bilayer.Iris.Start.Fee64
public import Bilayer.Iris.Start.Fee80
public import Bilayer.Iris.Start.Fee96
public import Bilayer.Iris.Start.Fee112
public import Bilayer.Iris.Start.Fee128
public import Bilayer.Iris.Start.Fee144
public import Bilayer.Iris.Start.Fee160
public import Bilayer.Iris.Start.Fee176
public import Bilayer.Iris.Start.Fee192
public import Bilayer.Iris.Start.Fee208
public import Bilayer.Iris.Start.Fee224
public import Bilayer.Iris.Start.Fee240
public import Bilayer.Iris.Start.Fee256
public import Bilayer.Iris.Start.Fee272
public import Bilayer.Iris.Start.Fee288
public import Bilayer.Iris.Start.Fee304
public import Bilayer.Iris.Start.Fee320
public import Bilayer.Iris.Start.Fee336
public import Bilayer.Iris.Start.Fee352
public import Bilayer.Iris.Start.Fee368
public import Bilayer.Iris.Start.Fee384
public import Bilayer.Iris.Start.Fee400
public import Bilayer.Iris.Start.Fee416
public import Bilayer.Iris.Start.Fee432
public import Bilayer.Iris.Start.Fee448
public import Bilayer.Iris.Start.Fee464
public import Bilayer.Iris.Start.Fee480
public import Bilayer.Iris.Start.Fee496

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

theorem all_fees : Verified (rates (unmarked Mix.codes) residual fees) 0 512 :=
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 0 256 256
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 0 128 128
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 0 64 64
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 0 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 0 16 16
  all_feesBlock0
  all_feesBlock16)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 32 16 16
  all_feesBlock32
  all_feesBlock48))
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 64 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 64 16 16
  all_feesBlock64
  all_feesBlock80)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 96 16 16
  all_feesBlock96
  all_feesBlock112)))
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 128 64 64
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 128 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 128 16 16
  all_feesBlock128
  all_feesBlock144)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 160 16 16
  all_feesBlock160
  all_feesBlock176))
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 192 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 192 16 16
  all_feesBlock192
  all_feesBlock208)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 224 16 16
  all_feesBlock224
  all_feesBlock240))))
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 256 128 128
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 256 64 64
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 256 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 256 16 16
  all_feesBlock256
  all_feesBlock272)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 288 16 16
  all_feesBlock288
  all_feesBlock304))
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 320 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 320 16 16
  all_feesBlock320
  all_feesBlock336)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 352 16 16
  all_feesBlock352
  all_feesBlock368)))
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 384 64 64
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 384 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 384 16 16
  all_feesBlock384
  all_feesBlock400)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 416 16 16
  all_feesBlock416
  all_feesBlock432))
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 448 32 32
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 448 16 16
  all_feesBlock448
  all_feesBlock464)
  (@Verified.join (rates (unmarked Mix.codes) residual fees) 480 16 16
  all_feesBlock480
  all_feesBlock496)))))

end XY.Square.Layers.Both.Atlas.Start
