module

public import Bilayer.Resolution.Convolution

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # Both layers, with the sign opposite between layers -/

theorem intensity_contrast (u : Wave (box n g)) (k : Rung n) :
    4 * vol (box n g) * intensity u (k,false) =
      ∑ σ, ‖u σ‖^2 * ‖fourier (contrast σ) k‖^2 := by
  rw [intensity_eq]
  erw [wave,wave,diagonal_mass,diagonal_mass]
  simp only [contrast_eq,mul_add,sum_add_distrib]

theorem move_sum (hg : 0 ≤ g) (hu : Ground (box n g) u) (F : Finset Cell) :
    (∑ σ, ‖u σ‖^2 * ∑ r, (move F (contrast σ) r)^2) =
    (Fintype.card (Rung n):ℝ) * ∑ σ, ‖u σ‖^2 * (window F σ)^2 := by
  have hi (a : Rung n) : (∑ σ, ‖u σ‖^2 * (window F (σ ∘ shift a))^2) =
      ∑ σ, ‖u σ‖^2 * (window F σ)^2 :=
    Fintype.sum_equiv (pre (shift a)) _ _ (fun σ => by erw [pre_apply,box_translate hg hu])
  simp only [move_contrast,mul_sum]
  rw [sum_comm]
  simp only [hi,sum_const,card_univ,nsmul_eq_mul,← mul_sum]

theorem weighted_sum (hg : 0 ≤ g) (hu : Ground (box n g) u) (F : Finset Cell) :
    4 * vol (box n g) * (∑ k, mask n F k * intensity u (k,false)) =
    (Fintype.card (Rung n):ℝ)^2 * ∑ σ, ‖u σ‖^2 * (window F σ)^2 := by
  rw [mul_sum]
  simp only [mul_left_comm (4 * vol (box n g)) (mask n F _) _,intensity_contrast]
  conv_lhs => simp only [mul_sum,mul_left_comm (mask n F _) (‖u _‖^2)]
  rw [sum_comm]
  simp only [← mul_sum,convolution]
  simp only [mul_left_comm (‖u _‖^2) (Fintype.card (Rung n):ℝ)]
  rw [← mul_sum,move_sum hg hu,sq,mul_assoc]

theorem window_identity (hg : 0 ≤ g) (hu : Ground (box n g) u) (hF : F.Nonempty) :
    Q F (box n g) u * vol (box n g) * (F.card:ℝ)^2 =
      ∑ k, mask n F k * intensity u (k,false) := by
  have hf : 0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  apply mul_left_cancel₀ (mul_pos (show (0:ℝ) < 4 by norm_num) (vol_pos (box n g))).ne'
  rw [weighted_sum hg hu,vol_cells]
  change 4 * ((Fintype.card (Rung n) : ℝ) * 2) * (Q F (box n g) u *
    ((Fintype.card (Rung n) : ℝ) * 2) * _) = _
  unfold Q window
  field_simp
  ring


end Bilayer.Resolution
