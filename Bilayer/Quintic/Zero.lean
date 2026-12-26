module

public import Bilayer.Quintic.Upper
public import Bilayer.Quintic.Lower
public import Bilayer.Signal.Totals

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A finite charge at the single singular mode -/

def excess (v b c : ℝ) := v+(b-1)^2/(4*c)
def fee (v b c : ℝ) := (excess v b c)^2/4

variable {v b c : ℝ} {u : Wave (box n g)}

theorem fee_bound (hc : 0 < c) {t : ℝ} (ht : 0 ≤ t) :
    v*t^2 ≤ fee v b c * t^1 + b*t^3 + c*t^4 := by
  have h₁ : v*t-(b-1)*t^2-c*t^3 ≤ excess v b c * t := by
    unfold excess
    field_simp
    linear_combination t * sq_nonneg (2*c*t+b-1)
  unfold fee
  linear_combination t*h₁ + t/4 * sq_nonneg (excess v b c-2*t)

theorem probe_fee (hu : Ground (box n g) u) (hc : 0 < c) (f : Site (box n g) → ℝ) :
    v*probe u f 2 ≤ fee v b c * probe u f 1 + b*probe u f 3 + c*probe u f 4 := by
  obtain ⟨U,t,ht,h⟩ := spectral_basis hu
  simp only [probe,moment_expansion h,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := fee_bound (v:=v) (b:=b) hc (ht i)
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem density_fee (hu : Ground (box n g) u) (hc : 0 < c) (p : Mode n) :
    v*densityAt u p 2 ≤ fee v b c * densityAt u p 1 + b*densityAt u p 3 + c*densityAt u p 4 := by
  unfold densityAt
  have hV := vol_pos (box n g)
  field_simp
  linear_combination probe_fee (v:=v) (b:=b) hu hc (ar p) + probe_fee (v:=v) (b:=b) hu hc (ai p)

theorem moments_fee (hu : Ground (box n g) u) (hc : 0 < c) (p : Mode n) :
    v*spectrum u p 2 ≤ fee v b c * spectrum u p 1 + b*spectrum u p 3 + c*spectrum u p 4 := by
  unfold Dynamic.spectrum
  linear_combination density_fee (v:=v) (b:=b) hu hc p/2 + density_fee (v:=v) (b:=b) hu hc (flipM p)/2

end Bilayer.Quintic
