module

public import Bilayer.Spread.Comm

/-! Evaluate the two first-rung contributions at opposite ends of the product. -/

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Matrix
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Sheet.Spread
open Bilayer (Rung)
open Bilayer.Pole (Vertex Bond operator amount firstSite lastSite)
open Bilayer.Layer (startOf)
open Dots (Dye)
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 900000
variable {w : World} {n m k l : ℕ} {g R : ℝ}
variable {A B : Op (Vertex n)} {S : Finset (Vertex n)}


def overlap {X : Type} [Add X] [Sub X] [DecidableEq X] (a b : X) (k l : ℕ) (i j : X) :=
  marked a b k (fun x => walk a b l (mark x) j) i +
    walk a b k (fun x => marked a b l (mark x) j) i

theorem charge_change (hn : 0 < n) (hg : 0 ≤ g) (ht : g ≤ 0.001)
    (i j : Vertex n) (c : Dye) (k l : ℕ) :
    ‖adOp (col g i c k) (col g j c l) - adOp (col 0 i c k) (col 0 j c l)‖/2 ≤
      g * overlap (Bilayer.ex n) (Bilayer.ey n) k l i.1 j.1 / 1000^(k+l) := by
  have h := (hold_pass hn ht j c l (k+1)).difference (by positivity) hn hg ht i c
  have h' := (hold_diff hn hg ht j c l (k+1)).pass (by positivity) hn
    (show (0:ℝ) ≤ 0.001 by norm_num) i c
  have hm (A B C D : Op (Vertex n)) :
      ‖adOp A B - adOp C D‖/2 ≤ charge B (A-C) + charge (B-D) C := by
    have he : adOp A B - adOp C D = adOp (A-C) B + adOp C (B-D) := by
      simp only [adOp,sub_mul,mul_sub]
      abel
    rw [he,charge_symm B,charge_symm (B-D),charge,charge,← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num)
  refine (hm _ _ _ _).trans ((add_le_add h h').trans (le_of_eq ?_))
  rw [overlap,Nat.cast_add,pow_add]
  unfold run diff
  ring

theorem column_star (g : ℝ) (i : Vertex n) (c : Dye) (k : ℕ) :
    (col g i c k)ᴴ = (-1:ℂ)^k • col g i c k :=
  iter_adjoint (Bilayer.Pole.hermitian _ _) (show (spin i c).IsHermitian from herm i c) k

theorem odd_chord (w : World) (g : ℝ) (p : Cell) (c : Dye) (k : ℕ) :
    2 * chord w g p k (k+1) c =
      (ev w.ψ (adOp (col g (point w 0) c k)ᴴ (col g (point w p) c (k+1)))).re := by
  let A := col g (point w 0) c k
  let B := col g (point w p) c (k+1)
  have h : (Aᴴ * B)ᴴ = -(B * Aᴴ) := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
    unfold A B
    rw [column_star,column_star,pow_succ,Matrix.smul_mul,Matrix.mul_smul]
    simp
  have hc := congrArg Complex.re (ev_adjoint w.ψ (Aᴴ * B))
  rw [h,ev_neg,Complex.neg_re,Complex.conj_re] at hc
  change 2 * (ev w.ψ (Aᴴ * B)).re = (ev w.ψ (adOp Aᴴ B)).re
  rw [adOp,ev_sub,Complex.sub_re]
  linarith only [hc]

theorem odd_loss (hn : 0 < w.L) (ht : w.g ≤ 0.001) (p : Cell) (c : Dye) (k : ℕ) :
    |chord w w.g p k (k+1) c - chord w 0 p k (k+1) c| ≤
    w.g * overlap (Bilayer.ex w.L) (Bilayer.ey w.L) k (k+1)
      (point w 0).1 (point w p).1 / 1000^(k+(k+1)) := by
  have hb := charge_change hn w.nonneg ht (point w 0) (point w p) c k (k+1)
  have h : ‖((-1:ℂ)^k)‖ = 1 := by simp
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num),← abs_of_pos
    (show (0:ℝ) < 2 by norm_num),← abs_mul,mul_sub,odd_chord,odd_chord,← Complex.sub_re,← ev_sub]
  refine (Bilayer.Layer.ev_le w.ground.1 _).trans ?_
  rw [column_star,column_star,smul_ad,smul_ad,← smul_sub,norm_smul,h,one_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [hb]

end XY.Square.Layers.Sheet.Spread
