module

public import Bilayer.Resolution.Color

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # The symmetric staggered window -/

def together (σ : Config (box n g)) (r : Rung n) :=
  sign r * (spin (σ (r,false)) + spin (σ (r,true)))

def symmetric (F : Finset Cell) (u : Wave (box n g)) :=
  (∑ σ, ‖u σ‖^2 * (move F (together σ) 0)^2) / (16 * (F.card:ℝ)^2)

def evenMode (k : Rung n) : Mode n := (k + corner n,true)

theorem together_eq (σ : Config (box n g)) (k : Rung n) :
    ‖fourier (together σ) k‖ ^ 2 =
    (mode (ar (evenMode k)) σ)^2 + (mode (ai (evenMode k)) σ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [mode,Fintype.sum_prod_type]
  simp only [fourier,Complex.re_sum,Complex.im_sum,← sq]
  apply congrArg₂ (· + ·) <;> apply congrArg (· ^ 2)
  · refine sum_congr rfl fun r _ => ?_
    simp [together,ar,basis,tau,sublatticeSign,evenMode,translated_char]
    ring
  · refine sum_congr rfl fun r _ => ?_
    simp [together,ai,basis,tau,sublatticeSign,evenMode,translated_char]
    ring

theorem intensity_together (u : Wave (box n g)) (k : Rung n) :
    4 * vol (box n g) * intensity u (evenMode k) =
      ∑ σ, ‖u σ‖^2 * ‖fourier (together σ) k‖^2 := by
  rw [intensity_eq]
  erw [wave,wave,diagonal_mass,diagonal_mass]
  simp only [together_eq,mul_add,sum_add_distrib]

theorem moved_together (F : Finset Cell) (σ : Config (box n g)) (a : Rung n) :
    (move F (together σ) a)^2 = (move F (together (σ ∘ shift a)) 0)^2 := by
  have he : move F (together σ) a = sign a * move F (together (σ ∘ shift a)) 0 := by
    simp only [move,mul_sum,zero_add,together,sign_add,mul_assoc]
    rfl
  rw [he,mul_pow,sign_sq,one_mul]

theorem together_sum (hg : 0 ≤ g) (hu : Ground (box n g) u) (F : Finset Cell) :
    (∑ σ, ‖u σ‖^2 * ∑ r, (move F (together σ) r)^2) =
    (Fintype.card (Rung n):ℝ) * ∑ σ, ‖u σ‖^2 * (move F (together σ) 0)^2 := by
  have hi (a : Rung n) : (∑ σ, ‖u σ‖^2 * (move F (together (σ ∘ shift a)) 0)^2) =
      ∑ σ, ‖u σ‖^2 * (move F (together σ) 0)^2 :=
    Fintype.sum_equiv (pre (shift a)) _ _ (fun σ => by erw [pre_apply,box_translate hg hu])
  conv_lhs =>
    simp only [mul_sum]
    rw [sum_comm]
  have hc (a : Rung n) : (∑ σ, ‖u σ‖^2 * (move F (together σ) a)^2) =
      ∑ σ, ‖u σ‖^2 * (move F (together σ) 0)^2 :=
    Eq.trans (sum_congr rfl fun σ _ => congrArg (‖u σ‖^2 * ·) (moved_together F σ a)) (hi a)
  simp only [hc,sum_const,card_univ,nsmul_eq_mul]

end Bilayer.Resolution
