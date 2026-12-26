module

public import Bilayer.Pole.Branch

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Bilayer.Order

variable {n : ℕ}
set_option maxHeartbeats 500000

theorem sum_cosine (p : Coord n) :
    ∑ a : Coord n, cosC (a*p) =
      if p = 0 then (Fintype.card (Coord n) : ℝ) else 0 := by
  have h : ∑ a : Coord n, unitC (a*p) =
      if p = 0 then (Fintype.card (Coord n) : ℂ) else 0 := by
    simpa only [unitC,Nat.cast_ite,Nat.cast_zero] using
      AddChar.sum_mulShift p (ZMod.isPrimitive_stdAddChar (side n))
  unfold cosC
  rw [← Complex.re_sum,h]
  split <;> simp

theorem cosines (p q : Coord n) :
    2*cosC p*cosC q = cosC (p-q)+cosC (p+q) := by
  simp only [cosC,sub_eq_add_neg,unitC_add,unitC_neg,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem cosine_orth (p q : Coord n) :
    ∑ a : Coord n, 2*cosC (a*p)*cosC (a*q) =
      (if p = q then (Fintype.card (Coord n) : ℝ) else 0) +
      (if p = -q then (Fintype.card (Coord n) : ℝ) else 0) := by
  simp only [cosines,← mul_sub,← mul_add,sum_add_distrib,sum_cosine,
    sub_eq_zero,eq_neg_iff_add_eq_zero]

def stratum (s : Bool) (p : Coord n) := sublatticeSign s * cosC p

theorem harmonic_grid (s : Bool) (p a : Coord n) :
    harmonic (stratum s p) a.val = sublatticeSign s ^ a.val * cosC (a*p) := by
  let z : Mode n := ((p,0),s)
  have he : stratum s p = (rotor false z).re := (rotor_re false z).symm
  rw [he,harmonic_pow _ (rotor_norm _ _)]
  change (((sublatticeSign s : ℂ) * unitC p)^a.val).re = _
  rw [mul_pow,unit_power,ZMod.natCast_zmod_val,mul_comm p,
    ← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re]
  rfl

theorem harmonic_orth (s : Bool) (p q : Coord n) :
    ∑ a : Coord n, 2*harmonic (stratum s p) a.val*harmonic (stratum s q) a.val =
      (if p = q then (Fintype.card (Coord n) : ℝ) else 0) +
      (if p = -q then (Fintype.card (Coord n) : ℝ) else 0) := by
  rw [← cosine_orth]
  refine sum_congr rfl fun a _ => ?_
  have he : (sublatticeSign s)^2 = 1 := by cases s <;> norm_num [sublatticeSign]
  rw [harmonic_grid,harmonic_grid]
  calc
    _ = (sublatticeSign s^2)^a.val * (2*cosC (a*p)*cosC (a*q)) := by
      rw [← pow_mul,mul_comm 2 a.val,pow_mul]
      ring
    _ = _ := by rw [he,one_pow,one_mul]

def cosineCoeff (s : Bool) (f : ℝ → ℝ) (a : Coord n) :=
  (∑ p : Coord n, f (stratum s p) * (2*harmonic (stratum s p) a.val)) /
    (2*Fintype.card (Coord n))

theorem select_cosine (s : Bool) (f : ℝ → ℝ) (q : Coord n) :
    ∑ a : Coord n, cosineCoeff s f a * harmonic (stratum s q) a.val =
      f (stratum s q) := by
  have h : 0 < (Fintype.card (Coord n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have ha (p a : Coord n) :
      f (stratum s p) * (2*harmonic (stratum s p) a.val) * harmonic (stratum s q) a.val =
      f (stratum s p) * (2*harmonic (stratum s p) a.val * harmonic (stratum s q) a.val) :=
    mul_assoc _ _ _
  simp only [cosineCoeff,div_mul_eq_mul_div,← sum_div,sum_mul,ha]
  rw [sum_comm]
  simp only [← mul_sum,harmonic_orth]
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
    mem_univ,↓reduceIte,stratum,cosC_neg]
  field_simp
  ring

end Bilayer.Pole
