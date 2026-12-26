module

public import Bilayer.Spread.Limit

/-! The two independent bounds may be combined separately for every displacement. -/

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


open Bands (rep)

def whole (k : ℕ) : ℕ :=
  (2*k+1)*4001^(2*k)*k.factorial*(k+1).factorial*1000

def actual (k : ℕ) (z : Cell) :=
  min (whole k) (overlap ((1,0):Cell) (0,1) k (k+1) 0 (rep z))

theorem whole_cast (k : ℕ) :
    (whole k:ℝ)/1000^(2*k+1) = pairCap k (k+1) := by
  rw [whole,pairCap,cap,cap]
  push_cast
  rw [two_mul k,pow_succ,pow_succ,pow_add,pow_add,
    show (4.001:ℝ) = 4001/1000 by norm_num,div_pow]
  ring

theorem both (k : ℕ) (z : Cell) :
    ∀ᶠ w in large, w.g ≤ 0.001 → ∀ c : Dye,
      |4*Bilayer.Dynamic.data w.u (point w 0) (point w (rep z)) (k+(k+1)) -
        pieceCost w (rep z) k (k+1) c / 2^(k+(k+1))| ≤
      (actual k z:ℝ) / 1000^(2*k+1) * w.g := by
  have tend : Tendsto World.L large atTop := tendsto_comap
  filter_upwards [tend.eventually (eventually_gt_atTop 0),
    tend.eventually (translate k (k+1) 0 (rep z))] with w hn he ht c
  rw [actual]
  rcases le_total (whole k) (overlap ((1,0):Cell) (0,1) k (k+1) 0 (rep z)) with h|h
  · rw [min_eq_left h,whole_cast]
    exact piece_loss hn ht (rep z) c k (k+1)
  rw [min_eq_right h,← he,← full_chord w (rep z) c,zero_chord hn (rep z) c,
    mul_div_cancel_left₀ _ (by positivity)]
  refine (odd_loss hn ht (rep z) c k).trans (le_of_eq ?_)
  rw [show k+(k+1) = 2*k+1 by omega,div_mul_eq_mul_div,mul_comm w.g]
  rfl

theorem profile_both (k : ℕ) (z : Cell) :
    ∀ᶠ w in large, w.g ≤ 0.001 →
      |profile w (2*k+1) z - Bilayer.Layer.input w.u (2*k+1) z| ≤
      (actual k z:ℝ) / 1000^(2*k+1) * w.g / 4 := by
  filter_upwards [both k z] with w hd ht
  specialize hd ht
  rw [show k+(k+1) = 2*k+1 by omega] at hd
  have hs : |stagger (rep z)| = 1 := by
    rw [← phase_eq]
    unfold Bilayer.Layer.phase Bilayer.sublatticeSign
    split <;> norm_num
  rw [input_eq,profile,label,mul_div_assoc,← mul_sub,abs_mul,hs,one_mul,score,
    mul_comm (12:ℝ),← div_div,show (2*k+1)/2 = k by omega,
    show (2*k+1+1)/2 = k+1 by omega]
  simpa only [add_div] using! combine_three (hd .x) (hd .y) (hd .z)

end XY.Square.Layers.Sheet.Spread
