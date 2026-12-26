module

public import Bilayer.Dynamic.Derive

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The contributions of ordered incident edges

The factor of three is from the isotropic reduction. -/

section

variable {A : Type} [DecidableEq A]

def pairForm (D : A → A → ℝ) (F : A → A → A → A → ℝ) (i j k l : A) :=
  if i=k ∧ j=l then 6-2*D i j
  else if i=l ∧ j=k then -(6-2*D i j)
  else F i k j l - F i l j k

def pathForm (D : A → A → ℝ) (F : A → A → A → A → ℝ) (i j k l m : A) :=
  mixed D F i j m k l - mixed D F i j l k m

def outForm (D : A → A → ℝ) (F : A → A → A → A → ℝ) (i j k l m : A) :=
  if m=k then 2*(signAt i j k - signAt i j l) * D i j else pathForm D F i j k l m

def inForm (D : A → A → ℝ) (F : A → A → A → A → ℝ) (i j k l m : A) :=
  if m=l then 0 else pathForm D F i j l k m

end

variable {u : Wave P} {i j k l m : Site P} {z : ℂ}

theorem calc_pair (hz : ‖z‖ = 1) (hu : aligned z u) (hm : mass u = 1)
    (h : i ≠ j) (g : k ≠ l) :
    3 * prodR (current i j u) (current k l u) = pairForm (oneD u) (twoD u) i j k l := by
  rw [flow_pair hz hu h g,hm,mul_one,pairForm]

theorem calc_path (hz : ‖z‖ = 1) (hu : aligned z u) (h : i ≠ j)
    (g : k ≠ l) (f : l ≠ m) (a : k ≠ m) :
    3 * prodR (current i j u) (twig k l m u) = pathForm (oneD u) (twoD u) i j k l m := by
  rw [twig,LinearMap.sub_apply,sub_right,mul_sub,mul_apply_eq_comp,mul_apply_eq_comp,
    current_mixed hz hu h g a.symm f.symm,current_mixed hz hu h a g.symm f]
  rfl

theorem calc_out (hz : ‖z‖ = 1) (hu : aligned z u) (h : i ≠ j)
    (g : k ≠ l) (f : l ≠ m) :
    3 * prodR (current i j u) (ownOrTwig k l m u) = outForm (oneD u) (twoD u) i j k l m := by
  rw [ownOrTwig,outForm]
  split
  · rw [LinearMap.add_apply,LinearMap.sub_apply,add_right,sub_right]
    linear_combination 2*current_test hz hu h k - 2*current_test hz hu h l
  next a => exact calc_path hz hu h g f (Ne.symm a)

theorem calc_in (hz : ‖z‖ = 1) (hu : aligned z u) (h : i ≠ j)
    (g : k ≠ l) (f : k ≠ m) :
    3 * prodR (current i j u) ((if m=l then (0:Op P) else twig l k m) u) =
      inForm (oneD u) (twoD u) i j k l m := by
  rw [inForm]
  split
  · simp [prodR,pairing]
  next a => exact calc_path hz hu h g.symm f (Ne.symm a)

def fromSite (i : Site P) (f : Site P → ℝ) :=
  ∑ d, P.w d * f (nbr i d)

theorem flow_deriv (hz : ‖z‖ = 1) (hu : aligned z u) (h : i ≠ j) (g : k ≠ l) :
    3 * prodR (current i j u) (deriv (current k l) u) =
      fromSite l (outForm (oneD u) (twoD u) i j k l) -
      fromSite k (inForm (oneD u) (twoD u) i j k l) := by
  simp only [derive_current g,fromSite,LinearMap.sum_apply,LinearMap.smul_apply,
    prodR_sum,prodR_scale,LinearMap.sub_apply,sub_right,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  linear_combination (P.w d) * calc_out hz hu h g (nbr_ne l d) -
    (P.w d) * calc_in hz hu h g (nbr_ne k d)

end Bilayer.Dynamic
