module

public import Bilayer.Signal.Split
public import Bilayer.Dynamic.Modes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # At zero momentum, bound the second moment by the first and third -/

def fee (v b : ℝ) := v^2/(4*b)

variable {v b : ℝ} {u : Wave (box n g)}

theorem probe_fee (hu : Ground (box n g) u) (hb : 0 < b) (f : Site (box n g) → ℝ) :
    v*probe u f 2 ≤ fee v b * probe u f 1 + b*probe u f 3 := by
  obtain ⟨U,t,ht,h⟩ := spectral_basis hu
  simp only [probe,moment_expansion h,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : v*t i^2 ≤ fee v b * t i^1 + b*t i^3 := by
    have hi := ht i
    unfold fee
    field_simp
    linear_combination t i * sq_nonneg (2*b*t i-v)
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem density_fee (hu : Ground (box n g) u) (hb : 0 < b) (p : Mode n) :
    v*densityAt u p 2 ≤ fee v b * densityAt u p 1 + b*densityAt u p 3 := by
  unfold densityAt
  have hV := vol_pos (box n g)
  field_simp
  linear_combination probe_fee (v:=v) hu hb (ar p) + probe_fee (v:=v) hu hb (ai p)

theorem moments_fee (hu : Ground (box n g) u) (hb : 0 < b) (p : Mode n) :
    v*spectrum u p 2 ≤ fee v b * spectrum u p 1 + b*spectrum u p 3 := by
  unfold Dynamic.spectrum
  linear_combination density_fee (v:=v) hu hb p/2 + density_fee (v:=v) hu hb (flipM p)/2

end Bilayer.Signal
