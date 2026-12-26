module

public import Bilayer.Pole.Amplitude

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Bilayer.Order

variable {n : ℕ} {ι : Type} [Fintype ι]
set_option maxHeartbeats 500000

/-- Chebyshev polynomials of the first kind, also at the endpoints. -/
def harmonic (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | k+2 => 2*x*harmonic x (k+1) - harmonic x k

theorem harmonic_pow (z : ℂ) (hz : ‖z‖ = 1) (k : ℕ) :
    harmonic z.re k = (z^k).re := by
  have h : z * conj z = 1 := by
    rw [Complex.mul_conj,← Complex.sq_norm,hz]; norm_num
  induction k using Nat.twoStepInduction with
  | zero => simp [harmonic]
  | one => simp [harmonic]
  | more k ih ih' =>
    have ha : z^(k+2) = (2*z.re : ℝ) * z^(k+1) - z^k := by
      rw [← Complex.add_conj,pow_succ z (k+1),pow_succ z k]
      linear_combination -(z^k) * h
    rw [harmonic,ih,ih',ha,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]

theorem rotor_re (d : Bool) (p : Mode n) :
    (rotor d p).re = parityM p * cosC (axis d p) := by
  simp [rotor,cosC]

theorem rotor_norm (d : Bool) (p : Mode n) :
    ‖rotor d p‖ = 1 := by
  rw [rotor,norm_mul,unitC_norm,mul_one]
  rcases p with ⟨q,_|_⟩ <;> simp [parityM,sublatticeSign]

def gram (r t : CellIndex) (x y : ℝ) :=
  harmonic x (r.1+t.1+1) * harmonic y r.2 * harmonic y t.2

theorem pair_response (d : Bool) (p : Mode n) (r t : CellIndex) :
    (rotor d p * response p d r * response p d t).re =
      gram r t (rotor d p).re (rotor (!d) p).re := by
  simp only [gram,harmonic_pow _ (rotor_norm _ _),response]
  rw [show rotor d p * (rotor d p ^ r.1 * ((rotor (!d) p ^ r.2).re : ℂ)) *
      (rotor d p ^ t.1 * ((rotor (!d) p ^ t.2).re : ℂ)) =
      rotor d p ^ (r.1+t.1+1) * ((rotor (!d) p ^ r.2).re : ℂ) *
      ((rotor (!d) p ^ t.2).re : ℂ) by ring]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]

def quadratic (r : ι → CellIndex) (f : ι → ℝ) (x y : ℝ) :=
  ∑ i, ∑ j, f i * f j * gram (r i) (r j) x y

theorem square_expansion (d : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    (rotor d p * (amplitude d r f p)^2).re =
      quadratic r f (rotor d p).re (rotor (!d) p).re := by
  rw [sq,← mul_assoc]
  simp only [amplitude,mul_sum,sum_mul,Complex.re_sum,quadratic]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← pair_response]
  rw [show rotor d p * (f j * response p d (r j)) * (f i * response p d (r i)) =
      ((f i * f j : ℝ) : ℂ) * (rotor d p * response p d (r i) * response p d (r j)) by
        rw [Complex.ofReal_mul]; ring]
  simp

end Bilayer.Pole
