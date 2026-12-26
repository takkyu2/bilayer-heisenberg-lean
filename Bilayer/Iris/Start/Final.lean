module

public import Bilayer.Iris.Start.Test0
public import Bilayer.Iris.Start.Test8
public import Bilayer.Iris.Start.Test16
public import Bilayer.Iris.Start.Test24
public import Bilayer.Iris.Start.Test32
public import Bilayer.Iris.Start.Test40
public import Bilayer.Iris.Start.Test48
public import Bilayer.Iris.Start.Test56
public import Bilayer.Iris.Start.Test64
public import Bilayer.Iris.Start.Test72
public import Bilayer.Iris.Start.Test80
public import Bilayer.Iris.Start.Test88
public import Bilayer.Iris.Start.Test96
public import Bilayer.Iris.Start.Test104
public import Bilayer.Iris.Start.Test112
public import Bilayer.Iris.Start.Test120
public import Bilayer.Iris.Start.Test128
public import Bilayer.Iris.Start.Test136
public import Bilayer.Iris.Start.Test144
public import Bilayer.Iris.Start.Test152
public import Bilayer.Iris.Start.Test160
public import Bilayer.Iris.Start.Test168
public import Bilayer.Iris.Start.Test176
public import Bilayer.Iris.Start.Test184
public import Bilayer.Iris.Start.Test192
public import Bilayer.Iris.Start.Test200
public import Bilayer.Iris.Start.Test208
public import Bilayer.Iris.Start.Test216
public import Bilayer.Iris.Start.Test224
public import Bilayer.Iris.Start.Test232
public import Bilayer.Iris.Start.Test240
public import Bilayer.Iris.Start.Test248
public import Bilayer.Iris.Start.Test256
public import Bilayer.Iris.Start.Test264
public import Bilayer.Iris.Start.Test272
public import Bilayer.Iris.Start.Test280
public import Bilayer.Iris.Start.Test288
public import Bilayer.Iris.Start.Test296
public import Bilayer.Iris.Start.Test304
public import Bilayer.Iris.Start.Test312
public import Bilayer.Iris.Start.Test320
public import Bilayer.Iris.Start.Test328
public import Bilayer.Iris.Start.Test336
public import Bilayer.Iris.Start.Test344
public import Bilayer.Iris.Start.Test352
public import Bilayer.Iris.Start.Test360
public import Bilayer.Iris.Start.Test368
public import Bilayer.Iris.Start.Test376
public import Bilayer.Iris.Start.Test384
public import Bilayer.Iris.Start.Test392
public import Bilayer.Iris.Start.Test400
public import Bilayer.Iris.Start.Test408
public import Bilayer.Iris.Start.Test416
public import Bilayer.Iris.Start.Test424
public import Bilayer.Iris.Start.Test432
public import Bilayer.Iris.Start.Test440
public import Bilayer.Iris.Start.Test448
public import Bilayer.Iris.Start.Test456
public import Bilayer.Iris.Start.Test464
public import Bilayer.Iris.Start.Test472
public import Bilayer.Iris.Start.Test480
public import Bilayer.Iris.Start.Test488
public import Bilayer.Iris.Start.Test496
public import Bilayer.Iris.Start.Test504
public import Bilayer.Iris.Start.Bound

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

theorem all_zero : Verified (Dots.closed ∘ signed) 0 512 :=
  (@Verified.join (Dots.closed ∘ signed) 0 256 256
  (@Verified.join (Dots.closed ∘ signed) 0 128 128
  (@Verified.join (Dots.closed ∘ signed) 0 64 64
  (@Verified.join (Dots.closed ∘ signed) 0 32 32
  (@Verified.join (Dots.closed ∘ signed) 0 16 16
  (@Verified.join (Dots.closed ∘ signed) 0 8 8
  all_zeroBlock0
  all_zeroBlock8)
  (@Verified.join (Dots.closed ∘ signed) 16 8 8
  all_zeroBlock16
  all_zeroBlock24))
  (@Verified.join (Dots.closed ∘ signed) 32 16 16
  (@Verified.join (Dots.closed ∘ signed) 32 8 8
  all_zeroBlock32
  all_zeroBlock40)
  (@Verified.join (Dots.closed ∘ signed) 48 8 8
  all_zeroBlock48
  all_zeroBlock56)))
  (@Verified.join (Dots.closed ∘ signed) 64 32 32
  (@Verified.join (Dots.closed ∘ signed) 64 16 16
  (@Verified.join (Dots.closed ∘ signed) 64 8 8
  all_zeroBlock64
  all_zeroBlock72)
  (@Verified.join (Dots.closed ∘ signed) 80 8 8
  all_zeroBlock80
  all_zeroBlock88))
  (@Verified.join (Dots.closed ∘ signed) 96 16 16
  (@Verified.join (Dots.closed ∘ signed) 96 8 8
  all_zeroBlock96
  all_zeroBlock104)
  (@Verified.join (Dots.closed ∘ signed) 112 8 8
  all_zeroBlock112
  all_zeroBlock120))))
  (@Verified.join (Dots.closed ∘ signed) 128 64 64
  (@Verified.join (Dots.closed ∘ signed) 128 32 32
  (@Verified.join (Dots.closed ∘ signed) 128 16 16
  (@Verified.join (Dots.closed ∘ signed) 128 8 8
  all_zeroBlock128
  all_zeroBlock136)
  (@Verified.join (Dots.closed ∘ signed) 144 8 8
  all_zeroBlock144
  all_zeroBlock152))
  (@Verified.join (Dots.closed ∘ signed) 160 16 16
  (@Verified.join (Dots.closed ∘ signed) 160 8 8
  all_zeroBlock160
  all_zeroBlock168)
  (@Verified.join (Dots.closed ∘ signed) 176 8 8
  all_zeroBlock176
  all_zeroBlock184)))
  (@Verified.join (Dots.closed ∘ signed) 192 32 32
  (@Verified.join (Dots.closed ∘ signed) 192 16 16
  (@Verified.join (Dots.closed ∘ signed) 192 8 8
  all_zeroBlock192
  all_zeroBlock200)
  (@Verified.join (Dots.closed ∘ signed) 208 8 8
  all_zeroBlock208
  all_zeroBlock216))
  (@Verified.join (Dots.closed ∘ signed) 224 16 16
  (@Verified.join (Dots.closed ∘ signed) 224 8 8
  all_zeroBlock224
  all_zeroBlock232)
  (@Verified.join (Dots.closed ∘ signed) 240 8 8
  all_zeroBlock240
  all_zeroBlock248)))))
  (@Verified.join (Dots.closed ∘ signed) 256 128 128
  (@Verified.join (Dots.closed ∘ signed) 256 64 64
  (@Verified.join (Dots.closed ∘ signed) 256 32 32
  (@Verified.join (Dots.closed ∘ signed) 256 16 16
  (@Verified.join (Dots.closed ∘ signed) 256 8 8
  all_zeroBlock256
  all_zeroBlock264)
  (@Verified.join (Dots.closed ∘ signed) 272 8 8
  all_zeroBlock272
  all_zeroBlock280))
  (@Verified.join (Dots.closed ∘ signed) 288 16 16
  (@Verified.join (Dots.closed ∘ signed) 288 8 8
  all_zeroBlock288
  all_zeroBlock296)
  (@Verified.join (Dots.closed ∘ signed) 304 8 8
  all_zeroBlock304
  all_zeroBlock312)))
  (@Verified.join (Dots.closed ∘ signed) 320 32 32
  (@Verified.join (Dots.closed ∘ signed) 320 16 16
  (@Verified.join (Dots.closed ∘ signed) 320 8 8
  all_zeroBlock320
  all_zeroBlock328)
  (@Verified.join (Dots.closed ∘ signed) 336 8 8
  all_zeroBlock336
  all_zeroBlock344))
  (@Verified.join (Dots.closed ∘ signed) 352 16 16
  (@Verified.join (Dots.closed ∘ signed) 352 8 8
  all_zeroBlock352
  all_zeroBlock360)
  (@Verified.join (Dots.closed ∘ signed) 368 8 8
  all_zeroBlock368
  all_zeroBlock376))))
  (@Verified.join (Dots.closed ∘ signed) 384 64 64
  (@Verified.join (Dots.closed ∘ signed) 384 32 32
  (@Verified.join (Dots.closed ∘ signed) 384 16 16
  (@Verified.join (Dots.closed ∘ signed) 384 8 8
  all_zeroBlock384
  all_zeroBlock392)
  (@Verified.join (Dots.closed ∘ signed) 400 8 8
  all_zeroBlock400
  all_zeroBlock408))
  (@Verified.join (Dots.closed ∘ signed) 416 16 16
  (@Verified.join (Dots.closed ∘ signed) 416 8 8
  all_zeroBlock416
  all_zeroBlock424)
  (@Verified.join (Dots.closed ∘ signed) 432 8 8
  all_zeroBlock432
  all_zeroBlock440)))
  (@Verified.join (Dots.closed ∘ signed) 448 32 32
  (@Verified.join (Dots.closed ∘ signed) 448 16 16
  (@Verified.join (Dots.closed ∘ signed) 448 8 8
  all_zeroBlock448
  all_zeroBlock456)
  (@Verified.join (Dots.closed ∘ signed) 464 8 8
  all_zeroBlock464
  all_zeroBlock472))
  (@Verified.join (Dots.closed ∘ signed) 480 16 16
  (@Verified.join (Dots.closed ∘ signed) 480 8 8
  all_zeroBlock480
  all_zeroBlock488)
  (@Verified.join (Dots.closed ∘ signed) 496 8 8
  all_zeroBlock496
  all_zeroBlock504))))))

end XY.Square.Layers.Both.Atlas.Start
