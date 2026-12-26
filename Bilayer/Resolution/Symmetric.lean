module

public import Bilayer.Resolution.Even

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # Spectral representation of the symmetric window -/

theorem even_weighted_sum (hg : 0 ≤ g) (hu : Ground (box n g) u) (F : Finset Cell) :
    4 * vol (box n g) * (∑ k, mask n F k * intensity u (evenMode k)) =
    (Fintype.card (Rung n):ℝ)^2 * ∑ σ, ‖u σ‖^2 * (move F (together σ) 0)^2 := by
  rw [mul_sum]
  simp only [mul_left_comm (4 * vol (box n g)) (mask n F _) _,intensity_together]
  conv_lhs => simp only [mul_sum,mul_left_comm (mask n F _) (‖u _‖^2)]
  rw [sum_comm]
  simp only [← mul_sum,convolution]
  simp only [mul_left_comm (‖u _‖^2) (Fintype.card (Rung n):ℝ)]
  rw [← mul_sum,together_sum hg hu,sq,mul_assoc]

theorem even_identity (hg : 0 ≤ g) (hu : Ground (box n g) u) (hF : F.Nonempty) :
    symmetric F u * vol (box n g) * (F.card:ℝ)^2 =
      ∑ k, mask n F k * intensity u (evenMode k) := by
  have hf : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  apply mul_left_cancel₀ (mul_pos (show (0:ℝ) < 4 by norm_num) (vol_pos (box n g))).ne'
  rw [even_weighted_sum hg hu,vol_cells]
  change 4 * ((Fintype.card (Rung n) : ℝ) * 2) * (symmetric F u *
    ((Fintype.card (Rung n) : ℝ) * 2) * _) = _
  unfold symmetric
  field_simp
  ring


end Bilayer.Resolution
