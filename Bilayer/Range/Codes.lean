module

public import Bilayer.Range.Rays

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep


/-! # Common denominators for all activations of the observation link -/

def divider (z : ℕ → ℕ) (L : List Pin) (S : Sheet) : ℤ :=
  (L.map (fun _ => 2)).prod * (S.map (Port.denom z)).prod

def emit (z : ℕ → ℕ) (b : Bool) (L : List Pin) (S : Sheet) (l t : List Pin) (y : ℕ) : Ink :=
  Ink.many (fun m =>
    (Ink.all (inInt b l y m) L).mul (Ink.all (outInt z b l t y m) S)) (states l)

variable {z : ℕ → ℕ}

theorem divider_pos (z : ℕ → ℕ) (L : List Pin) (S : Sheet) : 0 < divider z L S :=
  mul_pos (Ink.prod_pos L (fun _ => by norm_num : ∀ _ : Pin, (0:ℤ) < 2))
    (Ink.prod_pos S (Port.denom_pos z))

theorem emit_eq (hz : z 8 = 0) (b : Bool) (L : List Pin) (S : Sheet) (l t : List Pin)
    (y : ℕ) :
    (emit z b L S l t y).cast = (divider z L S : ℂ) * compact z b L S l t y := by
  unfold emit compact
  apply Ink.many_spec
  intro m
  rw [Ink.cast_mul,Ink.all_spec (u:=fun _ => 2) (g:=inside b l y m) L (inInt_spec b l y m),
    Ink.all_spec _ (outInt_spec hz b l t y m),divider,Int.cast_mul]
  ring

def divisor (z : ℕ → ℕ) (H : Plate) : ℤ :=
  divider z H.left H.white * divider z H.right H.black

def pulseVal (z : ℕ → ℕ) (H : Plate) (x y : ℕ) : ℤ :=
  let l := flips H.left false x y
  let t := flips H.right true x y
  ((emit z false H.left H.white l t y).mul (emit z true H.right H.black t l y)).r

theorem divisor_pos (z : ℕ → ℕ) (H : Plate) : 0 < divisor z H :=
  mul_pos (divider_pos ..) (divider_pos ..)

theorem pulseVal_eq (hz : z 8 = 0) (H : Plate) (x y : ℕ) :
    (pulseVal z H x y : ℝ) = (divisor z H : ℝ) * (corr z H x y).re := by
  rw [← Complex.re_ofReal_mul]
  unfold pulseVal corr
  dsimp only
  rw [← Ink.cast_re,Ink.cast_mul,emit_eq hz,emit_eq hz,Complex.ofReal_intCast,
    divisor,Int.cast_mul]
  congr 1
  ring

theorem from_mask {P : Period} {a : Atlas} {c : Chart P} {r : Cells P}
    {H : Plate} {x y : ℕ}
    (h : Laid a c r) (hs : H.Sound a) (hw : Large P 16) (hz : z 8 = 0)
    (ha : Active H x y) {u : ℝ} {A : Op P} (hm : Masked c x y u A) :
    (divisor z H : ℝ) * avg (trial (envelope (long z P))) A = u * (pulseVal z H x y : ℝ) := by
  rw [in_chart h hs hw hz ha hm,pulseVal_eq hz,mul_left_comm]

end Bilayer.Range
