module

public import Bilayer.Angular.Sharp.Criterion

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

/-! A polynomial change of the angular price on the gapped layer branch.
Only the second equality in certified uses candidate data. -/

def merge : List ℤ → List ℤ → List ℤ
  | [], v => v
  | v, [] => v
  | a::u, b::v => (a+b) :: merge u v

def conv : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a::u, v => merge (v.map (a*·)) (0 :: conv u v)

theorem horner_merge (z : ℝ) (v w : List ℤ) :
    horner z (merge v w) = horner z v + horner z w := by
  induction v generalizing w with
  | nil => simp [merge,horner]
  | cons a v ih =>
    cases w with
    | nil => simp [merge,horner]
    | cons b w => rw [merge,horner,horner,horner,ih,Int.cast_add]; ring

theorem horner_times (z : ℝ) (a : ℤ) (v : List ℤ) :
    horner z (v.map (a*·)) = a * horner z v := by
  induction v with
  | nil => simp [horner]
  | cons b v ih =>
    rw [List.map_cons,horner,Int.cast_mul,ih,horner]
    ring

theorem horner_conv (z : ℝ) (v w : List ℤ) :
    horner z (conv v w) = horner z v * horner z w := by
  induction v with
  | nil => simp [conv,horner]
  | cons a v ih =>
    rw [conv,horner_merge,horner_times,horner,Int.cast_zero,ih,horner]
    ring

structure Cover where
  num : List ℤ
  den : ℤ
  root : List ℤ

def certified (C : Cover) (j : ℤ) : Prop :=
  0 < C.den ∧ conv [j+2000,-2000] C.num =
    merge [j*C.den] (conv [2000,-2000] (conv C.root C.root))

instance (C : Cover) (j : ℤ) : Decidable (certified C j) := by
  unfold certified
  infer_instance

def valueAt (C : Cover) (z : ℝ) := horner z C.num / (C.den:ℝ)

theorem envelope {C : Cover} {j : ℤ} (hc : certified C j) {z : ℝ} (hz : z ≤ 1) :
    (2*(1-z) + j/1000) * valueAt C z ≥ j/1000 := by
  have hd : (0:ℝ) < C.den := by exact_mod_cast hc.1
  have he := congrArg (horner z) hc.2
  simp only [horner_merge,horner_conv,horner,Int.cast_add,Int.cast_mul,Int.cast_neg,
    Int.cast_ofNat,mul_zero,add_zero] at he
  unfold valueAt
  rw [ge_iff_le,← mul_div_assoc,le_div_iff₀ hd]
  linarith only [he,mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (horner z C.root))]

def change (C : Cover) (r z : ℝ) := 1+(r-1)*valueAt C z

theorem covers {p : Price} {C : Cover} {z r : ℝ} (hc : certified C p.ref)
    (hp : 0 < p.ratio) (hz : z ≤ 1) (hg : 0 ≤ g) (hr : 1 ≤ r) (h : p.ratio ≤ r*g) :
    0 < change C r z ∧
    4-4*z+2*p.ratio ≤ change C r z * (4-4*z+2*g) := by
  have hv : p.ratio ≤ (2*(1-z) + p.ratio) * valueAt C z := envelope hc hz
  have hw : 0 < valueAt C z :=
    pos_of_mul_pos_right (lt_of_lt_of_le hp hv) (by linarith)
  have ha : 1 ≤ change C r z := le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hr) hw.le)
  refine ⟨by linarith,?_⟩
  by_cases ht : p.ratio ≤ g
  · nlinarith only [ht,mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ 4-4*z+2*g)]
  have hge : g ≤ (2*(1-z) + g) * valueAt C z := by
    rcases le_total 1 (valueAt C z) with h₁|h₁
    · exact (by linarith : g ≤ (2*(1-z)+g)).trans
        (le_mul_of_one_le_right (by linarith) h₁)
    nlinarith only [hv,mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (sub_nonneg.mpr h₁)]
  unfold change
  linarith only [h,mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr hr)]

end Bilayer.Angular.Taper
