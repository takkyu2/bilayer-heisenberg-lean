module

public import Bilayer.Triplet.Bell

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Cycling the three triplets in the real Bell basis

The signs of the equal-colour conversions require factors of i. Their
squares equal the ratio of the two Bell signs. -/

def cycle3 : Equiv.Perm Color where
  toFun a := if a = 0 then 0 else if a = 1 then 2 else if a = 2 then 3 else 1
  invFun a := if a = 0 then 0 else if a = 1 then 3 else if a = 2 then 1 else 2
  left_inv := by intro a; revert a; decide +kernel
  right_inv := by intro a; revert a; decide +kernel

@[simp] theorem cycle3_zero : cycle3 0 = 0 := rfl
@[simp] theorem cycle3_eq_zero (a : Color) : cycle3 a = 0 ↔ a = 0 :=
  cycle3.injective.eq_iff (a:=a) (b:=0)

def hue (a : Color) : ℂ := if a = 1 ∨ a = 2 then Complex.I else 1

@[simp] theorem hue_zero : hue 0 = 1 := by norm_num [hue]
@[simp] theorem hue_norm (a : Color) : ‖hue a‖ = 1 := by unfold hue; split <;> simp

theorem hue_pol (a : Color) :
    hue a * hue a * (pol (cycle3 a) : ℂ) = (pol a : ℂ) := by
  fin_cases a <;> norm_num [hue,pol,cycle3,Complex.I_mul_I]

theorem sq_pol (a : Color) : (pol a : ℂ)*(pol a : ℂ) = 1 := by
  unfold pol; split <;> norm_num

theorem hue_coupling (a b c d : Color) :
    (coupling a b c d : ℂ) * (hue c * hue d) =
      (hue a * hue b) * (coupling (cycle3 a) (cycle3 b) (cycle3 c) (cycle3 d) : ℂ) := by
  by_cases h : a = b
  · subst b
    by_cases h' : c = d
    · subst d
      by_cases he : a = c
      · simp [he,coupling]
      simp [coupling,he]
      have hh : (pol c : ℂ) * (hue c * hue c) = (pol (cycle3 c) : ℂ) := by
        fin_cases c <;> norm_num [hue,pol,cycle3,Complex.I_mul_I]
      linear_combination (pol a:ℂ) * hh - (pol (cycle3 c):ℂ) * hue_pol a
    simp [coupling,h']
  simp [coupling,h,moveSign]
  split
  next he => rw [he.1,he.2]; ring_nf
  simp

def tint (k : Key R) : ℂ := ∏ i, hue (k i)
def chroma : Equiv.Perm (Key R) := Equiv.arrowCongr (Equiv.refl R) cycle3

omit [Fintype R] [DecidableEq R] in
theorem chroma_at (k : Key R) (i : R) : chroma k i = cycle3 (k i) := rfl

omit [Fintype R] [DecidableEq R] in
@[simp] theorem chroma_zero : chroma (0 : Key R) = 0 := rfl

omit [DecidableEq R] in
@[simp] theorem occ_chroma (k : Key R) : occ (chroma k) = occ k := by
  ext; simp [chroma_at]

omit [DecidableEq R] in
@[simp] theorem tint_zero : tint (0 : Key R) = 1 := by simp [tint]

omit [DecidableEq R] in
@[simp] theorem tint_norm (k : Key R) : ‖tint k‖ = 1 := by simp [tint,norm_prod]

omit [DecidableEq R] in
theorem tint_mul {k l : Key R} (h : Disjoint (occ k) (occ l)) :
    chroma (k ⊔ l) = chroma k ⊔ chroma l ∧ tint (k ⊔ l) = tint k * tint l := by
  have hs (i : R) : k i = 0 ∨ l i = 0 := by
    by_contra! hn
    exact disjoint_left.mp h (mem_occ.mpr hn.1) (mem_occ.mpr hn.2)
  constructor
  · funext i
    rcases hs i with h|h <;> simp [chroma_at,Pi.sup_apply,h]
  unfold tint
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rcases hs i with h|h <;> simp [Pi.sup_apply,h]

def paint : Op R := lift (fun k => tint k • ket (chroma k))

@[simp] theorem paint_ket (k : Key R) :
    paint (ket k) = tint k • ket (chroma k) := lift_ket _ _

@[simp] theorem paint_one : paint (1 : Poly R) = 1 := by
  simpa only [ket_zero, tint_zero, chroma_zero,one_smul] using paint_ket (0 : Key R)

theorem paint_coeff (x : Poly R) (k : Key R) : paint x (chroma k) = tint k * x k := by
  change (∑ l, x l • tint l • ket (chroma l)) (chroma k) = _
  simp [mul_ite, mul_comm]

@[simp] theorem paint_vac (x : Poly R) : paint x 0 = x 0 := by
  simpa using paint_coeff x 0

theorem paint_mul (x y : Poly R) : paint (x*y) = paint x * paint y := by
  induction x using induction_on with
  | sum f h => simp only [sum_mul,map_sum,h]
  | scale c z h => simp only [smul_mul_assoc,map_smul,h]
  | basis k =>
    induction y using induction_on with
    | sum f h => simp only [mul_sum,map_sum,h]
    | scale c z h => simp only [mul_smul_comm,map_smul,h]
    | basis l =>
      rw [ket_mul,paint_ket,paint_ket,smul_mul_assoc,mul_smul_comm,ket_mul,
        occ_chroma,occ_chroma]
      split
      next hd => rw [paint_ket,(tint_mul hd).1,(tint_mul hd).2,mul_smul]
      simp

theorem paint_hit (i : R) (x : Poly R) : paint (hit i x) = hit i (paint x) := by
  ext k
  obtain ⟨k,rfl⟩ := chroma.surjective k
  simp only [paint_coeff,hit_apply,occ_chroma,mul_ite,mul_zero]

@[simp] theorem paint_pow (x : Poly R) (n : ℕ) : paint (x^n) = (paint x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,paint_mul,ih,pow_succ]

theorem paint_activity (i : R) (x : Poly R) :
    paint (activity i x) = activity i (paint x) := by
  simp only [activity,paint_mul,paint_hit,reciprocal,map_sum,paint_pow,map_sub,paint_one]

end Bilayer.Triplet
