module

public import Bilayer.Resolution.Fourier

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)} {F : Finset Cell}


/-! # Finite-window convolution in physical normalization -/

def move (F : Finset Cell) (f : Rung n → ℝ) (r : Rung n) :=
  ∑ x ∈ F, f (r + wrap n x)

theorem fourier_move (F : Finset Cell) (f : Rung n → ℝ) (k : Rung n) :
    fourier (move F f) k = (∑ x ∈ F, charC k (-wrap n x)) * fourier f k := by
  simp only [fourier,move,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (wrap n x)) _ _ fun r => ?_
  change _ = charC k (-wrap n x) * ((f (r + wrap n x) : ℂ) * charC k (r + wrap n x))
  rw [mul_left_comm,← charC_add,add_left_comm,neg_add_cancel,add_zero]

theorem convolution (F : Finset Cell) (f : Rung n → ℝ) :
    ∑ k, mask n F k * ‖fourier f k‖^2 =
      Fintype.card (Rung n) * ∑ r, (move F f r)^2 := by
  have h := parseval univ (id : Rung n → Rung n) (fun r => (move F f r : ℂ))
    (Set.injOn_id _)
  change (∑ k, ‖fourier (move F f) k‖^2) = _ at h
  simpa only [fourier_move,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,mask] using h

def contrast (σ : Config (box n g)) (r : Rung n) :=
  spin (σ (r,false)) - spin (σ (r,true))

theorem move_contrast (F : Finset Cell) (σ : Config (box n g)) (r : Rung n) :
    move F (contrast σ) r = window F (σ ∘ shift r) := rfl

theorem contrast_eq (σ : Config (box n g)) (k : Rung n) :
    ‖fourier (contrast σ) k‖ ^ 2 =
    (mode (ar (k,false)) σ)^2 + (mode (ai (k,false)) σ)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [mode,Fintype.sum_prod_type]
  simp only [fourier,Complex.re_sum,Complex.im_sum,← sq]
  apply congrArg₂ (· + ·) <;> apply congrArg (· ^ 2)
  · refine sum_congr rfl fun r _ => ?_
    simp [contrast,ar,basis,tau,sublatticeSign]
    ring
  · refine sum_congr rfl fun r _ => ?_
    simp [contrast,ai,basis,tau,sublatticeSign]
    ring


end Bilayer.Resolution
