module

public import Bilayer.Duplex.Price

/-! Interpolate evaluations in one state, keeping the stationary and energy contributions. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Interval
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


def slopeL : ℝ := 199579168469039 / 70368744177664
def slopeR : ℝ := 202584649227909 / 70368744177664
def costL : ℝ := 27491689541795819963960428260000 / 29710560942849126597578981376000
def costR : ℝ := 27997526264947033466442440905872 / 29710560942849126597578981376000

def upperValue (a b c d e f : ℝ) :=
  a + 0.022*b + (2030043*c + 44661*d + 983*e + 22*f) / 4194304000

def exactValue (g a b c d e f : ℝ) :=
  a + g*b + g^2*c + g^3*d + g^4*e + g^5*f

variable {s u v x y a b c d e f : ℝ}

theorem weighted (hs : 0 ≤ s) (hs' : s ≤ 1) (hv : 0 ≤ v)
    (hu : 0.33438925 + 0.0287725*(0.022*s) ≤ u + 3/4*(0.022*s)*v) :
    0.0221 ≤ (1-s)*(slopeL*u-costL) +
      s*(slopeR*(u + 3/4*0.022*v)-costR) := by
  have hp : 0 ≤ 1-s := sub_nonneg.mpr hs'
  have hw : 0 ≤ (1-s)*slopeL + s*slopeR :=
    add_nonneg (mul_nonneg hp (by unfold slopeL; norm_num))
      (mul_nonneg hs (by unfold slopeR; norm_num))
  have hc := mul_le_mul_of_nonneg_left hu hw
  have hd := mul_nonneg (mul_nonneg hs hp) hv
  have hk : 0.0221 ≤ ((1-s)*slopeL+s*slopeR)*(0.33438925+0.0287725*(0.022*s)) -
      ((1-s)*costL+s*costR) := by
    unfold slopeL slopeR costL costR
    linarith only [hp,sq_nonneg (1-s)]
  unfold slopeL slopeR at *
  linarith only [hk,hc,hd]

theorem stationary (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h : |(11-500*(0.022*s))*x+(0.022*s)*y| ≤
      |(0.022*s)*(11-500*(0.022*s))| * 9549129533616) :
    -0.00075 ≤ (1-s)*(x/70368744177664) + s*(y/(500*70368744177664)) := by
  rw [abs_of_nonneg (show 0 ≤ 0.022*s*(11-500*(0.022*s)) from
    mul_nonneg (by positivity) (by linarith))] at h
  linarith only [(abs_le.mp h).1,sq_nonneg (s-1/2)]

theorem loss {t z b : ℝ} (ht : -b ≤ t) (ht' : t ≤ b) (hz : |z| ≤ 1) :
    -b ≤ t*z := by
  have hh := mul_le_mul_of_nonneg_left hz (abs_nonneg t)
  rw [← abs_mul,mul_one] at hh
  exact (abs_le.mp (hh.trans (abs_le.mpr ⟨ht,ht'⟩))).1

theorem linearize (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    (1-s)*a+s*upperValue a b c d e f - 0.00019 ≤ exactValue (0.022*s) a b c d e f := by
  have hp (n : ℕ) := pow_le_pow_left₀ (show 0 ≤ 0.022*s by positivity)
    (show 0.022*s ≤ 0.022 by linarith) n
  have hn (n : ℕ) : 0 ≤ (0.022*s)^n := by positivity
  have h2 := loss (t:=(0.022*s)^2-s*2030043/4194304000) (b:=0.00013)
    (by linarith only [hs,sq_nonneg (s-1/2)]) (by
      linarith only [hs',mul_nonneg hs (sub_nonneg.mpr hs')]) hc
  have h3 := loss (t:=(0.022*s)^3-s*44661/4194304000) (b:=0.00002)
    (by linarith only [hs',hn 3]) (by linarith only [hs,hp 3]) hd
  have h4 := loss (t:=(0.022*s)^4-s*983/4194304000) (b:=0.00002)
    (by linarith only [hs',hn 4]) (by linarith only [hs,hp 4]) he
  have h5 := loss (t:=(0.022*s)^5-s*22/4194304000) (b:=0.00002)
    (by linarith only [hs',hn 5]) (by linarith only [hs,hp 5]) hf
  unfold upperValue exactValue
  linarith only [h2,h3,h4,h5]

theorem lower (hs : 0 ≤ s) (hs' : s ≤ 1) (hv : 0 ≤ v)
    (hu : 0.33438925 + 0.0287725*(0.022*s) ≤ u + 3/4*(0.022*s)*v)
    (h : |(11-500*(0.022*s))*x+(0.022*s)*y| ≤
      |(0.022*s)*(11-500*(0.022*s))| * 9549129533616)
    (hl : slopeL*u-costL+x/70368744177664 ≤ a)
    (hr : slopeR*(u+3/4*0.022*v)-costR+y/(500*70368744177664) ≤ upperValue a b c d e f)
    (hc : |c| ≤ 1) (hd : |d| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) :
    0.020731 + 1/20000 ≤ exactValue (0.022*s) a b c d e f := by
  have hw := weighted hs hs' hv hu
  have hx := stationary hs hs' h
  have hm := linearize (a:=a) (b:=b) hs hs' hc hd he hf
  have hp := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hs')
  have hq := mul_le_mul_of_nonneg_left hr hs
  linarith only [hw,hx,hm,hp,hq]

end XY.Square.Layers.Both.Interval
