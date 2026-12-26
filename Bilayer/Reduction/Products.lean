module

public import Bilayer.Reduction.Columns
public import Bilayer.Reduction.Exclude
public import Bilayer.Reduction.Isotropic

/-! Compare the two products in a common normalization. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer.Pole (shifted operator shifted_hermitian shifted_kernel changeBasis)
open Dots (Dye)
open scoped Matrix.Norms.L2Operator
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {k l : ℕ} {p : Cell} {c : Dye}

def chord (w : World) (g : ℝ) (p : Cell) (k l : ℕ) (c : Dye) :=
  (ev w.ψ ((col g (point w 0) c k)ᴴ * col g (point w p) c l)).re

theorem zero_col (hn : 0 < w.L) (p : Cell) (c : Dye) (k : ℕ) :
    wave w p c k = (Complex.I*2^k) • col 0 (point w p) c k := by
  induction k with
  | zero => simp [wave,col,ink]
  | succ k ih =>
    have h := exclude hn (wave_below w p c k)
    rw [ih,ad_smul] at h
    rw [wave,ih]
    conv_rhs => rw [col,Function.iterate_succ_apply']
    rw [pow_succ,← mul_assoc,mul_comm _ (2:ℂ),mul_smul (2:ℂ)]
    unfold col at h ⊢
    rw [h,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

theorem zero_chord (hn : 0 < w.L) (p : Cell) (c : Dye) (k l : ℕ) :
    pieceCost w p k l c = 2^(k+l) * chord w 0 p k l c := by
  rw [pieceCost,zero_col hn,zero_col hn,conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,ev_smul]
  have hh : star (Complex.I*2^k) * (Complex.I*2^l) = ((2^(k+l):ℝ):ℂ) := by
    change conj (Complex.I*2^k) * _ = _
    simp only [map_mul,map_pow,map_ofNat,Complex.conj_I]
    push_cast
    rw [pow_add,neg_mul,neg_mul,mul_mul_mul_comm,Complex.I_mul_I]
    ring
  rw [hh,Complex.re_ofReal_mul]
  rfl

theorem full_col (w : World) (i : Vertex w.L) (c : Dye) (k : ℕ) :
    col w.g i c k = (adOp (Bilayer.Pole.shifted w.u))^[k] (spin i c) := by
  have he : adOp (Bilayer.Pole.shifted w.u) = adOp (operator w.L w.g) := by
    funext A
    rw [Bilayer.Pole.shifted,linear_ad,smul_ad,show adOp 1 A = 0 by simp [adOp],smul_zero,add_zero]
  rw [he]; rfl

theorem full_chord (w : World) (p : Cell) (c : Dye) (k l : ℕ) :
    chord w w.g p k l c =
      4 * Bilayer.Dynamic.data w.u (point w 0) (point w p) (k+l) := by
  let i := point w 0
  let j := point w p
  have he : ev w.ψ ((col w.g i c k)ᴴ * col w.g j c l) =
      ev w.ψ (((Bilayer.Pole.shifted w.u)^k * spin i c)ᴴ *
        ((Bilayer.Pole.shifted w.u)^l * spin j c)) := by
    rw [full_col,full_col,World.ψ,Bilayer.Pole.apply_both,Bilayer.Pole.apply_both,
      iter_action (shifted_kernel w.ground),iter_action (shifted_kernel w.ground),
      Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  rw [chord,he,Matrix.conjTranspose_mul,herm,((Bilayer.Pole.shifted_hermitian w.u).pow k).eq,mul_assoc,
    ← mul_assoc ((Bilayer.Pole.shifted w.u)^k),← pow_add]
  exact spectral_axis w i j (k+l) c

end Sheet
end XY.Square.Layers
