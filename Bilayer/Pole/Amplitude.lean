module

public import Bilayer.Pole.Columns

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open RP Bilayer.Order

variable {n : ℕ} {ι : Type} [Fintype ι]
set_option maxHeartbeats 500000

def amplitude (d : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) : ℂ :=
  ∑ i, (f i : ℂ) * response p d (r i)

theorem hat_pattern (d s : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    hat (pattern n d s r f) p = if p.2 = s then amplitude d r f p else 0 := by
  rw [pattern,hat,imprint_sum,Fintype.sum_prod_type]
  have h (i : ι) :
      (∑ m, ((f i * weightOf s (r i) m : ℝ) : ℂ) * basis p (siteOf n d (r i) m)) =
        (f i : ℂ) * (if p.2 = s then response p d (r i) else 0) := by
    rw [← mode_sum,mul_sum]
    simp only [Complex.ofReal_mul,mul_assoc]
  by_cases hp : p.2 = s <;> simp only [h,hp,↓reduceIte,amplitude,mul_zero,sum_const_zero]

def swapSide (a : ι × Bool × Bool) : ι × Bool × Bool := (a.1,!a.2.1,a.2.2)

omit [Fintype ι] in
theorem swapSide_twice : Function.Involutive (swapSide (ι := ι)) := by
  rintro ⟨i,m,l⟩
  simp only [swapSide,Bool.not_not]

theorem hat_other (d s : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    hat (shadow (cut d 0) (pattern n d s r f)) p =
      conj (rotor d p) * conj (hat (pattern n d s r f) p) := by
  rw [hat_reflect,pattern,hat,imprint_sum _ _ (fun x => basis p (flipSite (cut d 0) x)),
    imprint_sum,← sum_neg_distrib,map_sum,mul_sum]
  refine Fintype.sum_equiv swapSide_twice.toPerm _ _ fun i => ?_
  rw [← mul_neg,across_column]
  simp only [Function.Involutive.coe_toPerm,swapSide,weightOf,map_mul,Complex.conj_ofReal]
  ring

theorem reflection_square (d s : Bool) (r : ι → CellIndex) (f : ι → ℝ) (p : Mode n) :
    reflectWeight d (pattern n d s r f) p =
      if p.2 = s then (rotor d p * (amplitude d r f p)^2).re else 0 := by
  rw [cross_weight,hat_other,map_mul,starRingEnd_self_apply,starRingEnd_self_apply,
    hat_pattern]
  split
  · congr 1
    ring
  simp

end Bilayer.Pole
