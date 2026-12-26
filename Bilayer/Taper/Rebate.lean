module

public import Bilayer.Taper.Sum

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

/-! # A lower envelope for the left endpoint

Write x=2(1−z), c=j/1000. The certificate establishes Q ≥ −c/(x+c)
as a square identity. For g ≥ c this entails (x+g) Q ≥ −g. The quadratic
factor (g−c)(2c−g)/c² is no larger than (g−c)/g on that half-line. -/

def reverseTest (C : Cover) (j : ℤ) : Prop :=
  0 < C.den ∧ conv [j+2000,-2000] C.num =
    merge [-j*C.den] ((conv C.root C.root).map (j*·))

instance (C : Cover) (j : ℤ) : Decidable (reverseTest C j) := by
  unfold reverseTest
  infer_instance

def reversePrice (C : Cover) (p : Price) (d : Shift) (j l : ℤ) : Prop :=
  reverseTest C p.ref ∧ Signal.flat (conv C.num p.altD) 0 (C.den*j) ∧
    Angular.flat (conv C.num d.altD) (C.den*l)

instance (C : Cover) (p : Price) (d : Shift) (j l : ℤ) :
    Decidable (reversePrice C p d j l) := by unfold reversePrice; infer_instance

variable {C : Cover} {p : Price} {c z θ : ℝ}

theorem reverse_envelope (hc : reverseTest C p.ref) (hp : 0 < p.ratio) (z : ℝ) :
    -p.ratio ≤ (2*(1-z) + p.ratio) * valueAt C z := by
  have hd : (0:ℝ) < C.den := by exact_mod_cast hc.1
  have he := congrArg (horner z) hc.2
  simp only [horner_merge,horner_times,horner_conv,horner,Int.cast_add,Int.cast_mul,
    Int.cast_neg,Int.cast_ofNat,mul_zero,add_zero] at he
  rw [Price.ratio] at hp ⊢
  unfold valueAt
  rw [← mul_div_assoc,le_div_iff₀ hd]
  linarith only [he,mul_nonneg hp.le (sq_nonneg (horner z C.root))]

theorem reverse_move (hc : reverseTest C p.ref) (hp : 0 < p.ratio)
    (hg : p.ratio ≤ g) (ht : 0 ≤ θ) (he : θ*g ≤ g-p.ratio) :
    Moving.Sufficient C p.ratio g (1+θ) := by
  intro z hz
  have h := reverse_envelope hc hp z
  have hx : 0 ≤ 2*(1-z) := by linarith
  have h₁ : -1 ≤ valueAt C z := by
    apply le_of_mul_le_mul_left _ (add_pos_of_nonneg_of_pos hx hp)
    linarith only [h,hx]
  have h₂ : -g ≤ (2*(1-z)+g)*valueAt C z := by
    linarith only [h,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hg)]
  have h₃ : 4-4*z+2*p.ratio ≤ change C (1+θ) z * (4-4*z+2*g) := by
    unfold change
    linarith only [he,mul_le_mul_of_nonneg_left h₂ ht]
  exact ⟨pos_of_mul_pos_left (lt_of_lt_of_le (by linarith) h₃) (by linarith),h₃⟩

/-- Positive in the interior of j ≤ 1000g ≤ 2j. Retaining the sign outside
the interval lets the same certificate be used at any nonnegative g. -/
def profit (j : ℤ) (g : ℝ) := (1000*g-j)*(2*j-1000*g)

theorem profit_le {j : ℤ} (hj : (0:ℝ) < j) (he : 0 < profit j g) :
    (j:ℝ)/1000 ≤ g ∧ (profit j g/(j:ℝ)^2)*g ≤ g-(j:ℝ)/1000 := by
  have h : (j:ℝ)/1000 ≤ g := by
    by_contra! h
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith : 1000*g-j ≤ 0)
      (by linarith : 0 ≤ 2*(j:ℝ)-1000*g)).not_gt he
  refine ⟨h,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold profit
  linarith only [pow_nonneg (by linarith : 0 ≤ 1000*g-j) 3]

def bonus (j a : ℤ) : Lin :=
  [(0,0,-2*a*j^2),(0,1,3000*a*j),(0,2,-1000000*a)]

theorem bonus_val (j a : ℤ) (u : Wave (box n g)) :
    Lin.val u (bonus j a) = a*profit j g := by
  simp only [bonus,Lin.val_cons,Lin.val_nil,obs_unit,profit]
  push_cast
  ring

end Bilayer.Angular.Taper
