module

public import Bilayer.Taper.Branch

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular.Taper
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

variable {C : Cover} {p : Price} {d : Shift} {j l m₀ : ℤ} {r : ℝ}

/-- The last two tests concern exact Fourier averages, including the
angular term with its own sign. No positivity of the increment is needed. -/
def priced (C : Cover) (p : Price) (d : Shift) (j l : ℤ) : Prop :=
  certified C p.ref ∧ Signal.flat (conv C.num p.altD) 0 (C.den*j) ∧
    Angular.flat (conv C.num d.altD) (C.den*l)

instance (C : Cover) (p : Price) (d : Shift) (j l : ℤ) :
    Decidable (priced C p d j l) := by unfold priced; infer_instance

theorem radial (hd : 0 < C.den) (ha : Signal.flat (conv C.num p.altD) 0 (C.den*j)) :
    ∀ᶠ n in atTop, (∑ i : Rung n, valueAt C (-gamma i)*p.charge' (-gamma i)) ≤
      grid n * (1000*j) := by
  have hD : (0:ℝ) < C.den := by exact_mod_cast hd
  have h := Signal.flat_lt ha
  simp only [Int.cast_zero,zero_mul,add_zero,Int.cast_mul] at h
  filter_upwards [large_side (conv C.num p.altD).length] with n hn
  have hh := (Signal.grid_flat _ (.inr rfl) hn).trans_le
    (mul_le_mul_of_nonneg_left h.le (grid_pos n).le)
  simp only [neg_one_mul] at hh
  have he : (∑ i : Rung n, valueAt C (-gamma i)*p.charge' (-gamma i)) * C.den =
      1000 * ∑ i : Rung n, horner (-gamma i) (conv C.num p.altD) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [horner_conv,Price.charge',valueAt]
    field_simp
  apply le_of_mul_le_mul_right _ hD
  rw [he]
  linarith only [hh]

theorem lateral (hd : 0 < C.den) (ha : Angular.flat (conv C.num d.altD) (C.den*l)) :
    ∀ᶠ n in atTop, (∑ i : Rung n, valueAt C (-gamma i)*
      (1000*(weight i*horner (-gamma i) d.altD))) ≤ grid n * (1000*l) := by
  have hD : (0:ℝ) < C.den := by exact_mod_cast hd
  filter_upwards [Angular.grid_flat ha (.inr rfl)] with n hn
  simp only [neg_one_mul,Int.cast_mul] at hn
  have he : (∑ i : Rung n, valueAt C (-gamma i)*
      (1000*(weight i*horner (-gamma i) d.altD))) * C.den =
      1000 * ∑ i : Rung n, weight i*horner (-gamma i) (conv C.num d.altD) := by
    rw [sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [horner_conv,valueAt]
    field_simp
  apply le_of_mul_le_mul_right _ hD
  rw [he]
  linarith only [hn]

theorem moved {F : Rung n → ℝ} {x y : ℝ} (hr : 1 ≤ r)
    (h : ∑ i, F i ≤ x) (hb : ∑ i, valueAt C (-gamma i) * F i ≤ y) :
    ∑ i, change C r (-gamma i) * F i ≤ x + (r-1)*y := by
  simp only [change,add_mul,one_mul,mul_assoc,sum_add_distrib,← mul_sum]
  exact add_le_add h (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hr))

def shiftPrice (s : Totals) (j : ℤ) : Totals :=
  ⟨s.u,s.t,s.t',s.d+1000*(s.d'-j),j⟩

end Bilayer.Angular.Taper
