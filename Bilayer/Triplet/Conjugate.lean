module

public import Bilayer.Triplet.Activity

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-!
# Similarity transformation and subtraction of the vacuum column

An interaction on a pair commutes with every creation polynomial missing
both ends. The same is true after conjugation, so the subtracted operator
kills every column missing the pair.
-/

abbrev Op (R : Type) := Module.End ℂ (Poly R)

def create (x : Poly R) : Op R where
  toFun y := x * y
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

def stripVac : Op R where
  toFun x := x - x 0 • (1 : Poly R)
  map_add' x y := by rw [add_apply, add_smul]; abel
  map_smul' c x := by rw [smul_apply, RingHom.id_apply, smul_sub, smul_smul]

@[simp] theorem stripVac_apply (x : Poly R) (k : Key R) :
    stripVac x k = if k = 0 then 0 else x k := by
  change (x - _ • (1 : Poly R)) k = _
  by_cases hk : k = 0 <;> simp [hk]

@[simp] theorem stripVac_one : stripVac (1 : Poly R) = 0 := by ext; simp

@[simp] theorem stripVac_of_zero {x : Poly R} (h : x 0 = 0) : stripVac x = x := by
  ext k
  by_cases hk : k = 0 <;> simp [hk,h]

theorem total_strip (x : Poly R) : total (stripVac x) ≤ total x := by
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k = 0 <;> simp [hk]

def dressed (V : Op R) (x : Poly R) : Op R :=
  create (reciprocal x) ∘ₗ V ∘ₗ create x

def fluct (V : Op R) (x : Poly R) : Op R := dressed V x - create (dressed V x 1)

theorem dressed_eq (V : Op R) (x y : Poly R) :
    dressed V x y = reciprocal x * V (x*y) := rfl

@[simp] theorem dressed_one (V : Op R) (x : Poly R) :
    dressed V x 1 = reciprocal x * V x := by rw [dressed_eq,mul_one]

theorem fluct_eq (V : Op R) (x y : Poly R) :
    fluct V x y = dressed V x y - dressed V x 1 * y := rfl

@[simp] theorem fluct_one (V : Op R) (x : Poly R) : fluct V x 1 = 0 := by
  rw [fluct_eq,mul_one,sub_self]

@[simp] theorem fluct_strip (V : Op R) (x y : Poly R) : fluct V x (stripVac y) = fluct V x y := by
  change fluct V x (y - y 0 • (1 : Poly R)) = _
  rw [map_sub,map_smul,fluct_one,smul_zero,sub_zero]

def OnPair (i j : R) (V : Op R) : Prop :=
  ∀ z y : Poly R, hit i z = 0 → hit j z = 0 → V (z*y) = z * V y

variable {i j : R} {x : Poly R} {V : Op R} {r v : ℝ}

theorem OnPair.localize (h : OnPair i j V) (hx : x 0 = 1) (y : Poly R) :
    dressed V x y = localInverse i j x * V (localFactor i j x * y) := by
  have hi : hit i (outside i j x) = 0 := hit_away i _
  have hj : hit j (outside i j x) = 0 := by
    rw [outside,hit_away_comm,hit_away,map_zero]
  have hf : x*y = outside i j x * (localFactor i j x * y) := by
    rw [← mul_assoc, mul_comm (outside i j x), restore_pair i j hx]
  rw [dressed_eq, hf, h _ _ hi hj, remove_pair i j hx]
  nth_rw 1 [← mul_assoc]
  rw [mul_left_comm (reciprocal x), reciprocal_mul hx, mul_one]

theorem OnPair.fluct_vanish (h : OnPair i j V) {y : Poly R}
    (hi : hit i y = 0) (hj : hit j y = 0) (x : Poly R) : fluct V x y = 0 := by
  rw [fluct_eq, dressed_one, dressed_eq, mul_comm x y, h _ _ hi hj, mul_left_comm, mul_comm y,
    sub_self]

theorem OnPair.dressed_bound (h : OnPair i j V) (hx : x 0 = 1)
    (hi : total (activity i x) ≤ r) (hj : total (activity j x) ≤ r) (hv : 0 ≤ v)
    (hV : ∀ z, total (V z) ≤ v * total z) (y : Poly R) :
    total (dressed V x y) ≤ v * (1+r)^4 * total y := by
  obtain ⟨hf,hr⟩ := total_local hi hj
  rw [h.localize hx]
  refine (total_mul _ _).trans ?_
  have hy := total_nonneg y
  exact (mul_le_mul hr ((hV _).trans (mul_le_mul_of_nonneg_left
    ((total_mul _ _).trans (mul_le_mul_of_nonneg_right hf hy)) hv))
    (total_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem OnPair.fluct_bound (h : OnPair i j V) (hx : x 0 = 1)
    (hi : total (activity i x) ≤ r) (hj : total (activity j x) ≤ r) (hv : 0 ≤ v)
    (hV : ∀ z, total (V z) ≤ v * total z) (y : Poly R) :
    total (fluct V x y) ≤ 2 * v * (1+r)^4 * (total (hit i y) + total (hit j y)) := by
  have hvan : fluct V x (outside i j y) = 0 := by
    apply h.fluct_vanish
    · rw [outside, hit_away]
    · rw [outside, hit_away_comm, hit_away, map_zero]
  have hy : y - outside i j y = hit i y + away i (hit j y) := by
    rw [outside, away_eq j, map_sub, away_eq i]
    abel
  have ht : total (y - outside i j y) ≤ total (hit i y) + total (hit j y) := by
    rw [hy]
    exact (total_add _ _).trans (add_le_add le_rfl (total_away _ _))
  have he : fluct V x y = fluct V x (y - outside i j y) := by
    rw [map_sub, hvan, sub_zero]
  rw [he, fluct_eq]
  have hd := h.dressed_bound hx hi hj hv hV
  refine (total_sub _ _).trans ((add_le_add (hd _) ((total_mul _ _).trans
    (mul_le_mul_of_nonneg_right (hd 1) (total_nonneg _)))).trans ?_)
  rw [total_one, mul_one, ← two_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem total_op {B : Op R} {v : ℝ} (h : ∀ k, total (B (ket k)) ≤ v) (x : Poly R) :
    total (B x) ≤ v * total x := by
  conv_lhs => rw [← expand x, map_sum]
  conv_rhs => rw [total,mul_sum]
  refine (total_sum _ _).trans (sum_le_sum fun k _ => ?_)
  rw [map_smul, total_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h k) (norm_nonneg _)

def Equation (B : Op R) (t : ℝ) (x : Poly R) (e : ℂ) :=
  number x + (t:ℂ) • B x = e • x

variable {e : ℂ} {t ε K : ℝ}

theorem transformed_vac (hx : x 0 = 1) (he : Equation V t x e) :
    weighted x + (t:ℂ) • dressed V x 1 = e • (1 : Poly R) := by
  have h := congrArg (fun z : Poly R => reciprocal x * z) he
  change reciprocal x * (number x + (t:ℂ) • V x) = reciprocal x * (e • x) at h
  rw [mul_add, mul_comm _ (number x), mul_smul_comm, mul_smul_comm,
    reciprocal_mul hx, ← dressed_one] at h
  exact h

theorem mass_equation (hx : x 0 = 1) (he : Equation V t x e) (ht : 0 ≤ t) :
    total (weighted x) = t * total (stripVac (dressed V x 1)) := by
  have h := congrArg stripVac (transformed_vac hx he)
  rw [map_add, map_smul, map_smul, stripVac_one, smul_zero,
    stripVac_of_zero (weighted_vac x), add_eq_zero_iff_eq_neg] at h
  rw [h,total_neg,total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht]

theorem transformed_column (hx : x 0 = 1) (he : Equation V t x e) (y : Poly R) :
    reciprocal x * (number (x*y) + (t:ℂ) • V (x*y)) =
    e • y + (number y + (t:ℂ) • fluct V x y) := by
  have h := congrArg (fun z : Poly R => z * y) (transformed_vac hx he)
  simp only [add_mul,smul_mul_assoc,one_mul] at h
  rw [← h,fluct_eq,smul_sub,number_mul,mul_add,mul_add,mul_smul_comm,
      ← dressed_eq,← mul_assoc,← mul_assoc,reciprocal_mul hx,one_mul,
      mul_comm (reciprocal x),← weighted]
  abel

theorem transformed_excitation (hx : x 0 = 1) (he : Equation V t x e)
    (y : Poly R) (hy : Equation V t (x*y) (e + (ε:ℂ))) :
    number (stripVac y) + (t:ℂ) • stripVac (fluct V x (stripVac y)) = (ε:ℂ) • stripVac y := by
  have h := transformed_column hx he y
  rw [show number (x*y) + (t:ℂ) • V (x*y) = _ from hy, mul_smul_comm, ← mul_assoc,
      reciprocal_mul hx, one_mul, add_smul, add_right_inj] at h
  have heq : number (stripVac y) = stripVac (number y) := by
    ext k
    by_cases hk : k = 0 <;> simp [hk]
  rw [heq,fluct_strip,← map_smul,← map_add,← h, map_smul]

/-- Column estimate after quotienting out the vacuum eigenvector. -/
theorem excitation_bound (hx : x 0 = 1) (he : Equation V t x e)
    (ht : 0 ≤ t) (hε : 0 < ε)
    (hb : ∀ z : Poly R, total (fluct V x z) ≤ K * total (number z))
    {w : Poly R} (hw : w ≠ 0) (hw' : Equation V t w (e + (ε:ℂ))) :
    1 - t*K ≤ ε := by
  let y := reciprocal x * w
  have hxy : x * y = w := by rw [show y = reciprocal x * w from rfl, ← mul_assoc,
    mul_reciprocal hx,one_mul]
  have hy := transformed_excitation hx he y (ε := ε) (by rw [hxy]; exact hw')
  let z := stripVac y
  have hz : z 0 = 0 := by simp [z]
  have hnz : z ≠ 0 := by
    intro hn
    have hn' : y = y 0 • (1 : Poly R) := sub_eq_zero.mp hn
    have h₁ : w = y 0 • x := by rw [← hxy, hn', mul_smul_comm, mul_one]; simp
    have h₂ : Equation V t w e := by
      rw [h₁]
      unfold Equation at *
      rw [map_smul, map_smul, smul_comm (t:ℂ), ← smul_add, he, smul_comm]
    have heq : (ε:ℂ) • w = 0 := by
      have e' := Eq.trans (show number w + (t:ℂ) • V w = _ from hw').symm h₂
      rw [add_smul, add_eq_left] at e'
      exact e'
    exact hw ((smul_eq_zero.mp heq).resolve_left (by exact_mod_cast hε.ne'))
  have hz' : 0 < total (number z) :=
    lt_of_lt_of_le ((total_nonneg z).lt_of_ne (fun h => hnz (total_eq_zero.mp h.symm)))
      (total_le_number hz)
  have heq : number z = (ε:ℂ) • z - (t:ℂ) • stripVac (fluct V x z) :=
    eq_sub_of_add_eq hy
  have h₁ : total (number z) ≤ ε * total (number z) + t * (K * total (number z)) := by
    calc
      _ ≤ total ((ε:ℂ) • z) + total ((t:ℂ) • stripVac (fluct V x z)) :=
        heq ▸ total_sub _ _
      _ = ε * total z + t * total (stripVac (fluct V x z)) := by
        simp only [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hε,abs_of_nonneg ht]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (total_le_number hz) hε.le)
        (mul_le_mul_of_nonneg_left ((total_strip _).trans (hb _)) ht)
  apply (mul_le_mul_iff_left₀ hz').mp
  linarith

end Bilayer.Triplet
