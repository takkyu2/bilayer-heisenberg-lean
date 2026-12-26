module

public import Bilayer.Duplex.Bridge
public import Bilayer.Duplex.Bounds
public import Bilayer.Duplex.Interpolation

/-! Two endpoint inequalities obtained by closing the signed page totals in radix 2^128. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


open Dots (Index)
open Dots.Atlas (Pages rates sumNat bill)
variable {w : World}

def startPage (p z a : Pages) (rem : ℕ → ℤ) : Pages :=
  (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.times (4194304000) p)
    (Dots.Atlas.times (-422212465065984000) z))
    (Dots.Atlas.times (-750) a))
    (slot 199 0 27488397334192622644115410272000))
    (slot 199 1 21066203173783066055849017344000))
    (bill rem))

theorem at_start {p z a : Pages} {rem : ℕ → ℤ} {f : Index}
    {c0 x l : ℝ}
    (hp : Amount Mix.codes 512 p w c0)
    (hz : Amount Mix.codes 512 z w x)
    (ha : Amount Mix.codes 512 a w l)
    (hl : 0 ≤ l)
    (hc : Dots.Verified (rates (unmarked Mix.codes) rem f) 0 512)
    (hn : sumNat f 512 = 3292207603197319845017988000)
    (hzero : Dots.Verified (Dots.closed ∘ startPage p z a rem) 0 512) :
    Interval.slopeL*target w-Interval.costL+x/70368744177664 ≤ c0/7083549724304467820544 := by
  obtain ⟨v,hv,hv'⟩ := bill_bound hc w
  have he := ((((((hp.mul (4194304000)).add
    (hz.mul (-422212465065984000))).add
    (ha.mul (-750))).add
    (slot_ok (by decide : 199 < 512) Mix.codes 0 27488397334192622644115410272000 w)).add
    (slot_ok (by decide : 199 < 512) Mix.codes 1 21066203173783066055849017344000 w)).add
    hv).done hzero
  rw [constant_ok,lateral_ok] at he
  rw [hn] at hv'
  unfold Interval.slopeL Interval.costL
  push_cast at he hv'
  linarith only [he,hv',hl]

def endPage (p q r s t u z a b : Pages) (rem : ℕ → ℤ) : Pages :=
  (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.join (Dots.Atlas.times (4194304000) p)
    (Dots.Atlas.times (92274688) q))
    (Dots.Atlas.times (2030043) r))
    (Dots.Atlas.times (44661) s))
    (Dots.Atlas.times (983) t))
    (Dots.Atlas.times (22) u))
    (Dots.Atlas.times (-844424930131968) z))
    (Dots.Atlas.times (-750) a))
    (Dots.Atlas.times (-375) b))
    (slot 199 0 27977227827669241057663048618224))
    (slot 199 1 21383441033760787795084836864000))
    (slot 0 0 117608925685684332872966602752))
    (bill rem))

theorem at_end {p q r s t u z a b : Pages} {rem : ℕ → ℤ} {f : Index}
    {c0 c1 c2 c3 c4 c5 y l m : ℝ}
    (hp : Amount Mix.codes 512 p w c0)
    (hq : Amount Mix.codes 512 q w c1)
    (hr : Amount Mix.codes 512 r w c2)
    (hs : Amount Mix.codes 512 s w c3)
    (ht : Amount Mix.codes 512 t w c4)
    (hu : Amount Mix.codes 512 u w c5)
    (hz : Amount Mix.codes 512 z w y)
    (ha : Amount Mix.codes 512 a w l)
    (hb : Amount Mix.codes 512 b w m)
    (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hc : Dots.Verified (rates (unmarked Mix.codes) rem f) 0 512)
    (hn : sumNat f 512 = 20298437277792408779392287648)
    (hzero : Dots.Verified (Dots.closed ∘ endPage p q r s t u z a b rem) 0 512) :
    Interval.slopeR*(target w+3/4*0.022*Bilayer.Order.rungC w.u)-Interval.costR+
      y/(500*70368744177664) ≤ Interval.upperValue (c0/7083549724304467820544) (c1/7083549724304467820544)
        (c2/7083549724304467820544) (c3/7083549724304467820544) (c4/7083549724304467820544) (c5/7083549724304467820544) := by
  obtain ⟨v,hv,hv'⟩ := bill_bound hc w
  have he := (((((((((((((hp.mul (4194304000)).add
    (hq.mul (92274688))).add
    (hr.mul (2030043))).add
    (hs.mul (44661))).add
    (ht.mul (983))).add
    (hu.mul (22))).add
    (hz.mul (-844424930131968))).add
    (ha.mul (-750))).add
    (hb.mul (-375))).add
    (slot_ok (by decide : 199 < 512) Mix.codes 0 27977227827669241057663048618224 w)).add
    (slot_ok (by decide : 199 < 512) Mix.codes 1 21383441033760787795084836864000 w)).add
    (slot_ok (by decide : 0 < 512) Mix.codes 0 117608925685684332872966602752 w)).add
    hv).done hzero
  rw [constant_ok,lateral_ok,vertical_ok] at he
  rw [hn] at hv'
  unfold Interval.slopeR Interval.costR Interval.upperValue
  push_cast at he hv'
  linarith only [he,hv',hl,hm]

end XY.Square.Layers.Both.Atlas
