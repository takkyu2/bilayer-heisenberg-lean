module

public import Bilayer.Weak.Penalty

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n L : ℕ} {P : Period} {u v : Wave (plane n)} {F : Finset Cell}

/-! # Translating the full planar spin in the occupation basis -/

theorem volume_eq (h : side n = L+3) : XY.volume L = (Fintype.card (Rung n) : ℝ) := by
  rw [XY.volume_eq,card_rungs,h]
  push_cast
  rfl

theorem averaged_sum (ψ : XY.Wave (XY.Site L)) (w : XY.Word Cell) :
    XY.volume L * (XY.averaged L ψ w).re =
      ∑ r : XY.Site L, (XY.pureMoments ψ (XY.relabel (XY.shiftMap L r) w)).re := by
  rw [← Complex.re_ofReal_mul,XY.averaged_eq,← mul_assoc,mul_inv_cancel₀
    (Complex.ofReal_ne_zero.mpr (XY.volume_pos _).ne'),one_mul,Complex.re_sum]

theorem hop_mean (ψ : XY.Wave (XY.Site L)) (x y : Cell) :
    XY.volume L * (XY.corr (XY.averaged L ψ) x y).re =
    ∑ r : XY.Site L, hopping ψ (XY.shiftMap L r x) (XY.shiftMap L r y) := by
  rw [XY.corr,averaged_sum]
  refine sum_congr rfl fun r _ => ?_
  let i := XY.shiftMap L r x
  let j := XY.shiftMap L r y
  change (XY.ev ψ (XY.wordOp [(i,true),(j,false)])).re = _
  rw [XY.hop_word]; rfl

theorem both_mean (ψ : XY.Wave (XY.Site L)) (x y : Cell) :
    XY.volume L * XY.Square.joint (XY.averaged L ψ) x y =
    ∑ r : XY.Site L, both ψ (XY.shiftMap L r x) (XY.shiftMap L r y) := by
  rw [XY.Square.joint,averaged_sum]
  refine sum_congr rfl fun r _ => ?_
  let i := XY.shiftMap L r x
  let j := XY.shiftMap L r y
  change (XY.ev ψ (XY.wordOp ([(i,true),(i,false)] ++ [(j,true),(j,false)]))).re = _
  rw [XY.wordOp_append,XY.hop_word,XY.hop_word]; rfl

theorem checker_mean {ψ : XY.Wave (XY.Site L)} (hψ : XY.mass ψ = 1) (x y : Cell) :
    XY.volume L * XY.Square.checkerCorr (XY.averaged L ψ) x y =
    ∑ r : XY.Site L, XY.Square.stagger x * XY.Square.stagger y *
      diagonal ψ (XY.shiftMap L r x) (XY.shiftMap L r y) := by
  rw [XY.Square.checkerCorr,mul_left_comm,← mul_sum]
  congr 1
  rw [mul_add,mul_sub,← mul_div_assoc,mul_add,both_mean,hop_mean,hop_mean]
  simp only [diagonal,hψ,sum_add_distrib,sum_sub_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  simp only [XY.volume]
  ring

def spot (n : ℕ) (r : Rung n) (x : Cell) := index n (r + wrap n x)

theorem shifted (h : side n = L+3) (r : Rung n) (x : Cell) :
    XY.shiftMap L (transport h r) x = sites h (spot n r x) := by
  rw [XY.shiftMap,← sites_project h,spot,sites_index,sites_index,map_add]

theorem spot_sign (r : Rung n) (x y : Cell) :
    sublatticeSign (spot n r x).2 * sublatticeSign (spot n r y).2 =
      XY.Square.stagger x * XY.Square.stagger y := by
  obtain ⟨z,rfl⟩ := wrap_onto n r
  simp only [spot,← map_add,sign_project,XY.Square.stagger_add]
  rw [mul_mul_mul_comm,XY.Square.stagger_unit,one_mul]

end Bilayer.Weak
