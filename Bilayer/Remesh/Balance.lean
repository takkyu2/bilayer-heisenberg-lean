module

public import Bilayer.Remesh.Bills

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

def costAll (B H : ℝ) := B+B+1+120+H+edge

theorem costAll_pos {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) : 0 < costAll B H := by
  unfold costAll edge
  linarith

set_option maxHeartbeats 1200000 in
theorem balance {X Y A E G Q T B H t : ℝ}
    (hY : 0 ≤ Y) (hXY : Y ≤ X) (hd : 0 < d) (hd' : d ≤ 1/2)
    (ht : 0 < t) (hH : 0 ≤ H) (hB : 0 ≤ B) (hQ : |Q| ≤ B) (hT : T ≤ B)
    (he : X^2-Y^2 ≤ d*X^2)
    (h₁ : A ≤ E + 4*(X^2-Y^2)*edge)
    (h₂ : (1-d)*E ≤ G + 4*d*(120*X*Y + H*Y^2))
    (h₃ : G ≤ 4*Y^2*((1-d)*Q + d*T + d))
    (h₄ : 2*d*costAll B H ≤ t) : A ≤ 4*X^2*(Q+t) := by
  have hX := hY.trans hXY
  have hp : 0 ≤ X^2 - Y^2 := sub_nonneg.mpr (pow_le_pow_left₀ hY hXY _)
  have hd₀ : 0 ≤ 1-d := by linarith
  have hj : -(1-d)*Q ≤ B := by
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hQ).1 hd₀,mul_nonneg hd.le hB]
  have hq : Y^2*((1-d)*Q) ≤ X^2*((1-d)*Q) + d*X^2*B := by
    linarith only [mul_le_mul_of_nonneg_left hj hp,mul_le_mul_of_nonneg_right he hB]
  have hs : Y^2*(T+1) ≤ X^2*(B+1) := by
    linarith only [mul_le_mul_of_nonneg_left hT (sq_nonneg Y),mul_nonneg hp hB,hp]
  have hc : 120*X*Y + H*Y^2 ≤ X^2*(120+H) := by
    linarith only [mul_le_mul_of_nonneg_left hXY hX,mul_nonneg hp hH]
  have hf : (1-d)*(X^2-Y^2)*edge ≤ d*X^2*edge := by
    apply mul_le_mul_of_nonneg_right _ (by norm_num [edge])
    linarith only [he,mul_nonneg hd.le hp]
  have ht' : d*costAll B H ≤ (1-d)*t := by
    linarith only [h₄,mul_le_mul_of_nonneg_right hd' ht.le]
  apply le_of_mul_le_mul_left _ (by linarith : 0 < 1-d)
  unfold costAll at ht'
  linarith only [mul_le_mul_of_nonneg_left h₁ hd₀,h₂,h₃,hq,hf,
    mul_le_mul_of_nonneg_left hs hd.le,mul_le_mul_of_nonneg_left hc hd.le,
    mul_le_mul_of_nonneg_left ht' (sq_nonneg X)]

end Bilayer.Remesh
