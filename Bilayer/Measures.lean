module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Ward/Products.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

def envelope (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ range n, (1 + t / (k + 1 : ℝ)^2)

def expBase : ℝ := 2 * Real.exp 1 ^ 3

theorem expBase_pos : 0 < expBase := by unfold expBase; positivity

theorem envelope_one_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : 1 ≤ envelope n t :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right (by positivity)

theorem envelope_head (q : ℕ) :
    envelope q ((q : ℝ)^2) ≤ (2 * Real.exp 1 ^ 2) ^ q := by
  calc
    _ ≤ ∏ k ∈ range q, ((2 * (q : ℝ)^2) / (k + 1 : ℝ)^2) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro k hk
      have h : (k : ℝ) + 1 ≤ q := by exact_mod_cast (mem_range.mp hk)
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) + 1) h 2
      rw [add_div_eq_mul_add_div _ _ (by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith
    _ = 2 ^ q * ((q : ℝ) ^ q / q.factorial) ^ 2 := by
      rw [prod_div_distrib, prod_const, card_range, prod_pow,
        Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := Real.pow_div_factorial_le_exp (q : ℝ) (by positivity) q
      rw [show Real.exp (q : ℝ) = Real.exp 1 ^ q by simp] at hh
      rw [← pow_mul (Real.exp 1) 2 q, Nat.mul_comm 2 q, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hh 2

theorem envelope_tail {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∏ k ∈ range n, (1 + (q : ℝ)^2 / ((q + k : ℕ) + 1 : ℝ)^2)) ≤ Real.exp q := by
  let f : ℕ → ℝ := fun k => (q : ℝ)^2 / ((q : ℝ) + k)
  have hf (k : ℕ) :
      (q : ℝ)^2 / ((q + k : ℕ) + 1 : ℝ)^2 ≤ f k - f (k + 1) := by
    unfold f
    push_cast
    rw [← add_assoc]
    have ha : 0 < (q : ℝ) + k := by positivity
    generalize (q : ℝ) + k = a at *
    field_simp
    nlinarith [sq_nonneg (q : ℝ)]
  calc
    _ ≤ ∏ k ∈ range n, Real.exp (f k - f (k + 1)) := by
      refine prod_le_prod₀ (fun _ _ => by positivity) ?_
      intro k _
      rw [add_comm]
      exact (add_le_add_left (hf k) _).trans (Real.add_one_le_exp _)
    _ = Real.exp (f 0 - f n) := by rw [← Real.exp_sum, sum_range_sub']
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      apply (sub_le_self _ (show 0 ≤ f n by unfold f; positivity)).trans
      unfold f
      simp only [Nat.cast_zero, add_zero]
      rw [div_le_iff₀ (by positivity : 0 < (q : ℝ))]
      exact le_of_eq (pow_two _)

theorem envelope_square (n : ℕ) {q : ℕ} (hq : 0 < q) :
    envelope n ((q : ℝ)^2) ≤ expBase ^ q := by
  have hh : envelope n ((q : ℝ)^2) ≤ envelope (q+n) ((q : ℝ)^2) :=
    prod_le_prod_of_subset_of_one_le₀ (range_mono (by omega)) (fun _ _ => by positivity)
      fun _ _ _ => le_add_of_nonneg_right (by positivity)
  refine hh.trans ?_
  rw [envelope, prod_range_add]
  apply (mul_le_mul (envelope_head q) (envelope_tail hq n) (by positivity) (by positivity)).trans
  rw [show Real.exp (q : ℝ) = Real.exp 1 ^ q by simp, ← mul_pow]
  apply le_of_eq
  unfold expBase
  congr 1
  ring

/-- Upper coefficients used at the energy scale c, with t the squared energy. -/
def upperTerm (c : ℝ) (j : ℕ) : ℝ :=
  expBase ^ (j+1) / (c * (j + 1 : ℝ)) ^ (2*j)

theorem upperTerm_nonneg {c : ℝ} (hc : 0 < c) (j : ℕ) : 0 ≤ upperTerm c j := by
  have := expBase_pos
  unfold upperTerm
  positivity

theorem envelope_bound (n : ℕ) {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) :
    envelope n (t / c^2) ≤ ∑ j ∈ range (n+1), upperTerm c j * t ^ j := by
  let w (j : ℕ) := t ^ j / (c * (j+1 : ℝ)) ^ (2*j)
  have hw (j : ℕ) : 0 ≤ w j := by unfold w; positivity
  calc
    _ ≤ ∑ j ∈ range (n+1), w j * envelope n ((↑(j+1 : ℕ) : ℝ)^2) := by
      simp only [envelope, prod_one_add, mul_sum]
      rw [sum_comm (s := range (n+1))]
      refine sum_le_sum fun s hs => ?_
      have hj : s.card ∈ range (n+1) := by
        have hk := card_le_card (mem_powerset.mp hs)
        rw [card_range] at hk
        exact mem_range.mpr (by omega)
      refine le_trans ?_ (single_le_sum (fun j _ => mul_nonneg (hw j)
        (prod_nonneg fun _ _ => by positivity)) hj)
      unfold w
      simp only [prod_div_distrib, prod_const, Nat.cast_add, Nat.cast_one]
      rw [mul_pow _ _ (2*s.card), pow_mul, pow_mul]
      have hp : 0 < (s.card : ℝ) + 1 := by positivity
      field_simp
      exact le_rfl
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      have he := mul_le_mul_of_nonneg_left (envelope_square n (Nat.succ_pos j)) (hw j)
      refine he.trans (le_of_eq ?_)
      unfold upperTerm w
      rw [pow_succ]
      ring

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/Approximation.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Polynomial

def line (ν t : ℝ) := ν^2 / (ν^2 + t)

def scale (c : ℝ) (k : ℕ) := 1 / (c * (k+1 : ℝ))

def denom (c ν : ℝ) (n : ℕ) : ℝ := ∏ k ∈ range n, (1 + ν * scale c k)

def parts (c : ℝ) : ℕ → ℝ[X] × ℝ[X]
  | 0 => (1, 0)
  | k+1 =>
    let (a,b) := parts c k
    (a - X * C (scale c k) * b, b + C (scale c k) * a)

def numerator (c ν : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | k+1 => C (1 + ν * scale c k) * numerator c ν k +
    C (ν * scale c k) * (parts c k).1

variable {c ν t : ℝ}

theorem scale_pos (hc : 0 < c) (k : ℕ) : 0 < scale c k := by
  unfold scale
  positivity

theorem denom_pos (hc : 0 < c) (hν : 0 < ν) (n : ℕ) : 0 < denom c ν n :=
  prod_pos fun k _ => add_pos zero_lt_one (mul_pos hν (scale_pos hc k))

theorem denom_harmonic (hc : 0 < c) (hν : 0 < ν) (n : ℕ) :
    1 + (ν / c) * ∑ k ∈ range n, (1 / (k + 1) : ℝ) ≤ denom c ν n := by
  induction n with
  | zero => simp [denom]
  | succ n ih =>
    have h : 1 ≤ denom c ν n :=
      one_le_prod₀ fun k _ => le_add_of_nonneg_right (mul_pos hν (scale_pos hc k)).le
    rw [sum_range_succ, denom, prod_range_succ]
    change _ ≤ denom c ν n * (1 + ν * scale c n)
    have he : ν / c * (1 / (n+1 : ℝ)) = ν * scale c n := by
      simp only [scale, div_eq_mul_inv, mul_inv_rev]
      ring
    rw [mul_add (ν / c), he]
    linarith [mul_le_mul_of_nonneg_right h (mul_pos hν (scale_pos hc n)).le]

theorem denom_tendsto (hc : 0 < c) (hν : 0 < ν) : Tendsto (denom c ν) atTop atTop := by
  apply tendsto_atTop_mono _ (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop
    (div_pos hν hc))
  intro n
  exact le_trans (le_add_of_nonneg_left zero_le_one) (denom_harmonic hc hν n)

theorem parts_norm (c t : ℝ) (n : ℕ) :
    (eval t (parts c n).1)^2 + t * (eval t (parts c n).2)^2 = envelope n (t / c^2) := by
  induction n with
  | zero => simp [parts, envelope]
  | succ n ih =>
    have he : t / c^2 / (n+1 : ℝ)^2 = t * scale c n ^ 2 := by
      simp only [scale, div_eq_mul_inv, mul_inv_rev, ← inv_pow]
      ring
    rw [envelope, prod_range_succ, he]
    simp only [parts, eval_sub, eval_add, eval_mul, eval_X, eval_C]
    unfold envelope at ih
    rw [← ih]
    ring

theorem numerator_identity (c : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) (n : ℕ) :
    denom c ν n * line ν t - eval t (numerator c ν n) =
      (ν^2 * eval t (parts c n).1 - ν * t * eval t (parts c n).2) / (ν^2 + t) := by
  induction n with
  | zero => simp [denom, line, numerator, parts]
  | succ n ih =>
    rw [denom, prod_range_succ]
    simp only [numerator, parts, eval_sub, eval_add, eval_mul, eval_X, eval_C]
    unfold denom at ih
    have hd : 0 < ν^2 + t := by positivity
    rw [show ∀ A B D F : ℝ, A * (1+B) * line ν t - ((1+B)*D + B*F) =
         (1+B) * (A * line ν t - D) - B*F by intros; ring, ih]
    field_simp
    ring

theorem residual_square (hν : 0 < ν) (ht : 0 ≤ t) (a b : ℝ) :
    ((ν^2 * a - ν * t * b) / (ν^2 + t))^2 ≤ a^2 + t*b^2 := by
  have hd : 0 < ν^2 + t := by positivity
  rw [div_pow, div_le_iff₀ (pow_pos hd _)]
  calc
    _ ≤ ν^2 * (ν^2 + t) * (a^2 + t*b^2) := by
      linarith [mul_nonneg (mul_nonneg ht (sq_nonneg ν)) (sq_nonneg (a + ν*b))]
    _ ≤ _ := by
      rw [mul_comm (a^2 + t*b^2), pow_two (ν^2 + t)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) hd.le) (by positivity)

theorem line_bound (hc : 0 < c) (hν : 0 < ν) (ht : 0 ≤ t) (n : ℕ) :
    |denom c ν n * line ν t - eval t (numerator c ν n)| ≤
      ∑ j ∈ range (n+1), upperTerm c j * t ^ j := by
  refine le_trans ?_ (envelope_bound n ht hc)
  rw [numerator_identity c hν ht]
  have ho := envelope_one_le n (div_nonneg ht (sq_nonneg c))
  apply abs_le_of_sq_le_sq _ (zero_le_one.trans ho)
  refine (residual_square hν ht _ _).trans ?_
  rw [parts_norm]
  exact le_self_pow₀ ho (by decide)

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/MomentLimits.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Polynomial

def integratePoly (m : ℕ → ℝ) (p : ℝ[X]) : ℝ := p.sum (fun j x => x * m j)

def allowance (m : ℕ → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n+1), upperTerm c j * m j

/-- Every finite positive spectrum obeys these polynomial tests. -/
def Fits (m : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ c, 0 < c → ∀ ν, 0 < ν → ∀ n : ℕ,
    |denom c ν n * f ν - integratePoly m (numerator c ν n)| ≤ allowance m c n

/-- A weak factorial bound on the limiting spectral moments. -/
def Growth (m : ℕ → ℝ) : Prop :=
  ∃ K A : ℝ, 0 ≤ K ∧ 0 < A ∧ ∀ j, m j ≤ K * (A * (j+1 : ℝ)) ^ (2*j)

variable {ι : Type*} [Fintype ι]

def moments (w t : ι → ℝ) (j : ℕ) : ℝ := ∑ i, w i * t i ^ j

def transform (w t : ι → ℝ) (ν : ℝ) : ℝ := ∑ i, w i * line ν (t i)

theorem integratePoly_moments (w t : ι → ℝ) (p : ℝ[X]) :
    integratePoly (moments w t) p = ∑ i, w i * eval (t i) p := by
  simp only [integratePoly, moments, Polynomial.eval_eq_sum, Polynomial.sum_def, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem fits_discrete {w t : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) :
    Fits (moments w t) (transform w t) := by
  intro c hc ν hν n
  rw [transform, integratePoly_moments, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simp only [allowance, moments, mul_sum]
  rw [sum_comm (s := range (n+1))]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm, ← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  refine (mul_le_mul_of_nonneg_left (line_bound hc hν (ht i) n) (hw i)).trans (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem allowance_term {K A c : ℝ} (hA : 0 < A) (_hc : 0 < c)
    (he : c^2 = 2 * expBase * A^2) (j : ℕ) :
    upperTerm c j * (K * (A * (j+1 : ℝ)) ^ (2*j)) = expBase * K * (1/2 : ℝ)^j := by
  have hb := expBase_pos
  unfold upperTerm
  rw [pow_succ, pow_mul _ 2 j, pow_mul _ 2 j, mul_pow c _ 2, he, mul_pow A _ 2]
  simp only [mul_pow, div_pow]
  field_simp
  simp

theorem bounded_allowance {m : ℕ → ℝ} (hg : Growth m) :
    ∃ c R : ℝ, 0 < c ∧ ∀ n, allowance m c n ≤ R := by
  obtain ⟨K,A,hK,hA,hm⟩ := hg
  let c := Real.sqrt (2 * expBase * A^2)
  have hb := expBase_pos
  have hc : 0 < c := by unfold c; positivity
  have he : c^2 = 2 * expBase * A^2 := Real.sq_sqrt (by positivity)
  refine ⟨c, expBase * K * 2, hc, fun n => ?_⟩
  calc
    _ ≤ ∑ j ∈ range (n+1), expBase * K * (1/2 : ℝ)^j := by
      refine sum_le_sum fun j _ => ?_
      rw [← allowance_term hA hc he]
      exact mul_le_mul_of_nonneg_left (hm j) (upperTerm_nonneg hc j)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1), div_le_iff_of_neg (by norm_num)]
      linarith [show 0 ≤ (1/2 : ℝ)^(n+1) by positivity]

variable {α : Type*} {l : Filter α} {m : ℕ → ℝ} {ma : α → ℕ → ℝ}
  {f : ℝ → ℝ} {fa : α → ℝ → ℝ}

theorem tendsto_poly (hm : ∀ j, Tendsto (fun a => ma a j) l (𝓝 (m j))) (p : ℝ[X]) :
    Tendsto (fun a => integratePoly (ma a) p) l (𝓝 (integratePoly m p)) := by
  simp only [integratePoly, Polynomial.sum_def]
  exact tendsto_finsetSum _ fun j _ => (hm j).const_mul _

theorem tendsto_allowance (hm : ∀ j, Tendsto (fun a => ma a j) l (𝓝 (m j)))
    (c : ℝ) (n : ℕ) : Tendsto (fun a => allowance (ma a) c n) l (𝓝 (allowance m c n)) :=
  tendsto_finsetSum _ fun j _ => (hm j).const_mul _

theorem fits_limit [l.NeBot] (ha : ∀ᶠ a in l, Fits (ma a) (fa a))
    (hm : ∀ j, Tendsto (fun a => ma a j) l (𝓝 (m j)))
    (hf : ∀ ν, 0 < ν → Tendsto (fun a => fa a ν) l (𝓝 (f ν))) : Fits m f := by
  intro c hc ν hν n
  exact le_of_tendsto_of_tendsto (((hf ν hν).const_mul _).sub (tendsto_poly hm _)).abs
    (tendsto_allowance hm c n) (ha.mono fun a h => h c hc ν hν n)

theorem tendsto_of_moments (ha : ∀ᶠ a in l, Fits (ma a) (fa a))
    (hm : ∀ j, Tendsto (fun a => ma a j) l (𝓝 (m j)))
    (hg : Growth m) (hf : Fits m f) {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun a => fa a ν) l (𝓝 (f ν)) := by
  obtain ⟨c,R,hc,hr⟩ := bounded_allowance hg
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n,hn⟩ := ((denom_tendsto hc hν).eventually
    (eventually_gt_atTop ((2*R+2) / ε))).exists
  have hd := denom_pos hc hν n
  have hp := (div_lt_iff₀ hε).mp hn
  filter_upwards [ha,
    (tendsto_allowance hm c n).eventually_lt_const (show allowance m c n < R+1 by linarith [hr n]),
    Metric.tendsto_nhds.mp (tendsto_poly hm (numerator c ν n)) 1 zero_lt_one]
    with a hfa hba hpa
  rw [Real.dist_eq] at hpa ⊢
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf c hc ν hν n)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hfa c hc ν hν n)
  obtain ⟨h₅,h₆⟩ := abs_lt.mp hpa
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ hd.le <;> linarith [hr n]

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/CompactSpectra.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open MeasureTheory
open scoped NNReal ENNReal

abbrev Interval := Set.Icc (0 : ℝ) 1
abbrev Spectrum := FiniteMeasure Interval

def profile (ν : ℝ) (x : Interval) := ν^2 * x.val / (ν^2 * x.val + (1 - x.val))

def curve (μ : Spectrum) (ν : ℝ) := ∫ x, profile ν x ∂(μ : Measure Interval)

/-- The total mass is the zeroth even moment of the weighted spectrum. -/
def Represents (m : ℕ → ℝ) (f : ℝ → ℝ) : Prop :=
  Fits m f ∧ ∃ μ : Spectrum, (μ.mass : ℝ) = m 0 ∧ ∀ ν, 0 < ν → f ν = curve μ ν

def compactEnergy (t : ℝ) (ht : 0 ≤ t) : Interval :=
  ⟨1 / (1+t), by
    constructor
    · positivity
    · exact (div_le_one (by positivity : 0 < 1+t)).mpr (by linarith)⟩

theorem profile_compactEnergy {ν t : ℝ} (hν : 0 < ν) (ht : 0 ≤ t) :
    profile ν (compactEnergy t ht) = line ν t := by
  have hd : 0 < 1 + t := by positivity
  simp only [compactEnergy, profile, line]
  rw [show ν^2 * (1/(1+t)) + (1 - 1/(1+t)) = (ν^2 + t)/(1+t) by field_simp; ring]
  field_simp

theorem profile_den_pos {ν : ℝ} (hν : 0 < ν) (x : Interval) :
    0 < ν^2 * x.val + (1 - x.val) := by
  rcases x.prop.1.eq_or_lt with he | he
  · rw [← he]; norm_num
  · exact add_pos_of_pos_of_nonneg (by positivity) (sub_nonneg.mpr x.prop.2)

theorem continuous_profile {ν : ℝ} (hν : 0 < ν) : Continuous (profile ν) := by
  unfold profile
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => (profile_den_pos hν x).ne')

theorem continuous_curve {ν : ℝ} (hν : 0 < ν) : Continuous (fun μ : Spectrum => curve μ ν) :=
  FiniteMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨profile ν, continuous_profile hν⟩)

variable {ι : Type*} [Fintype ι]

def atomic (w : ι → ℝ) (x : ι → Interval) : Spectrum :=
  ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i), by
    constructor
    simp [ENNReal.sum_lt_top]⟩

theorem atomic_integral {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (x : ι → Interval)
    (g : Interval → ℝ) :
    (∫ y, g y ∂(atomic w x : Measure Interval)) = ∑ i, w i * g (x i) := by
  simp only [atomic, FiniteMeasure.toMeasure_mk]
  rw [integral_finsetSum_measure]
  · refine sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · exact fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem represents_discrete {w t : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) :
    Represents (moments w t) (transform w t) := by
  let x := fun i => compactEnergy (t i) (ht i)
  refine ⟨fits_discrete hw ht, atomic w x, ?_, fun ν hν => ?_⟩
  · have hh := atomic_integral hw x (fun _ => (1 : ℝ))
    rw [integral_const, Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] at hh
    simpa [moments] using hh
  · rw [curve, atomic_integral hw]
    simp only [transform, x, profile_compactEnergy hν]

variable {α : Type*} {l : Filter α} [l.NeBot] {m : ℕ → ℝ} {ma : α → ℕ → ℝ}
  {fa : α → ℝ → ℝ}

/-- A compactness argument gives existence. The moment tests then give
convergence along the original filter at every strictly positive frequency. -/
theorem represents_limit (ha : ∀ᶠ a in l, Represents (ma a) (fa a))
    (hm : ∀ j, Tendsto (fun a => ma a j) l (𝓝 (m j))) (hg : Growth m) :
    ∃ f : ℝ → ℝ, Represents m f ∧ ∀ ν, 0 < ν → Tendsto (fun a => fa a ν) l (𝓝 (f ν)) := by
  have hs (a : α) : ∃ μ : Spectrum, Represents (ma a) (fa a) →
      (μ.mass : ℝ) = ma a 0 ∧ ∀ ν, 0 < ν → fa a ν = curve μ ν := by
    by_cases h : Represents (ma a) (fa a)
    · obtain ⟨μ,hμ⟩ := h.2
      exact ⟨μ, fun _ => hμ⟩
    · exact ⟨0, fun h' => False.elim (h h')⟩
  choose μ hμ using hs
  let M := Real.toNNReal (m 0 + 1)
  let F := Ultrafilter.of l
  have hF : (F : Filter α) ≤ l := Ultrafilter.of_le l
  have hbounded : {ρ : Spectrum | ρ.mass ≤ M} ∈ Ultrafilter.map μ F := by
    rw [Ultrafilter.mem_map]
    apply hF
    filter_upwards [ha, (hm 0).eventually_lt_const (show m 0 < m 0 + 1 by linarith)] with a h h'
    change (μ a).mass ≤ M
    rw [← NNReal.coe_le_coe, (hμ a h).1]
    exact h'.le.trans (Real.le_coe_toNNReal _)
  obtain ⟨ρ, _, hρ⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace Interval M).ultrafilter_le_nhds'
      (Ultrafilter.map μ F) hbounded
  rw [Ultrafilter.coe_map] at hρ
  have ht : Tendsto μ (F : Filter α) (𝓝 ρ) := hρ
  have hmass : (ρ.mass : ℝ) = m 0 := by
    apply tendsto_nhds_unique ((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).continuousAt.tendsto.comp ht)
    exact ((hm 0).mono_left hF).congr' ((ha.filter_mono hF).mono fun a h => (hμ a h).1.symm)
  have hcur (ν : ℝ) (hν : 0 < ν) : Tendsto (fun a => fa a ν) (F : Filter α) (𝓝 (curve ρ ν)) := by
    apply ((continuous_curve hν).continuousAt.tendsto.comp ht).congr'
    exact (ha.filter_mono hF).mono fun a h => ((hμ a h).2 ν hν).symm
  have hh := ha.mono (fun _ h => h.1)
  have hf := fits_limit (hh.filter_mono hF) (fun j => (hm j).mono_left hF) hcur
  exact ⟨curve ρ, ⟨hf, ρ, hmass, fun _ _ => rfl⟩, fun _ hν => tendsto_of_moments hh hm hg hf hν⟩

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/Atom.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open MeasureTheory

def regular : Set Interval := {x | 0 < x.val ∧ x.val < 1}

def inverseEnergy (x : Interval) : ℝ := Real.sqrt ((1-x.val) / x.val)

def endpoint (x : Interval) : ℝ := if x.val = 1 then 1 else 0

def atom (μ : Spectrum) : ℝ := ∫ x, endpoint x ∂(μ : Measure Interval)

def remainder (μ : Spectrum) : Measure ℝ :=
  Measure.map inverseEnergy ((μ : Measure Interval).restrict regular)

theorem measurable_regular : MeasurableSet regular :=
  (measurableSet_lt measurable_const measurable_subtype_coe).inter
    (measurableSet_lt measurable_subtype_coe measurable_const)

theorem measurable_inverseEnergy : Measurable inverseEnergy := by unfold inverseEnergy; fun_prop

theorem measurable_endpoint : Measurable endpoint := by
  exact Measurable.ite (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const measurable_const

theorem remainder_support (μ : Spectrum) : remainder μ (Set.Iic 0) = 0 := by
  rw [remainder, Measure.map_apply measurable_inverseEnergy measurableSet_Iic,
    Measure.restrict_apply (measurable_inverseEnergy measurableSet_Iic)]
  have he : inverseEnergy ⁻¹' Set.Iic 0 ∩ regular = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have hp : 0 < inverseEnergy x :=
      Real.sqrt_pos_of_pos (div_pos (sub_pos.mpr hx.2.2) hx.2.1)
    exact hp.not_ge hx.1
  rw [he, measure_empty]

theorem atom_nonneg (μ : Spectrum) : 0 ≤ atom μ := by
  apply integral_nonneg
  intro x
  unfold endpoint
  split <;> norm_num

theorem profile_endpoint {ν : ℝ} (hν : 0 < ν) (x : Interval) (hx : x.val = 1) :
    profile ν x = 1 := by
  simp [profile, hx, hν.ne']

theorem profile_bound {ν : ℝ} (hν : 0 < ν) (x : Interval) : ‖profile ν x‖ ≤ 1 := by
  have hx := x.prop.1
  have hd := profile_den_pos hν x
  rw [profile, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) hd.le),
    div_le_one hd]
  exact le_add_of_nonneg_right (sub_nonneg.mpr x.prop.2)

theorem profile_limit (x : Interval) :
    Tendsto (fun ν => profile ν x) (𝓝[>] (0 : ℝ)) (𝓝 (endpoint x)) := by
  by_cases he : x.val = 1
  · rw [endpoint, ite_eq_left he]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact (profile_endpoint hν x he).symm
  have hd : (0 : ℝ)^2 * x.val + (1 - x.val) ≠ 0 := by
    simp only [ne_eq, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_add, sub_eq_zero]
    exact Ne.symm he
  have hc : ContinuousAt (fun ν => profile ν x) (0 : ℝ) := by
    unfold profile
    exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  simpa [profile, endpoint, he] using hc.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)

theorem curve_limit (μ : Spectrum) : Tendsto (curve μ) (𝓝[>] 0) (𝓝 (atom μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (F := profile) (fun _ => 1)
  · filter_upwards [self_mem_nhdsWithin] with ν hν
    exact (continuous_profile hν).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ν hν
    exact Eventually.of_forall (profile_bound hν)
  · exact integrable_const _
  · exact Eventually.of_forall profile_limit

theorem profile_split {ν : ℝ} (hν : 0 < ν) :
    profile ν = fun x => endpoint x +
      regular.indicator (fun y => line ν (inverseEnergy y ^ 2)) x := by
  funext x
  by_cases hx : x.val = 1
  · have hn : x ∉ regular := fun h => h.2.ne hx
    rw [profile_endpoint hν x hx, endpoint, ite_eq_left hx, Set.indicator_of_notMem hn, add_zero]
  have he : x.val < 1 := x.prop.2.lt_of_ne hx
  rw [endpoint, ite_eq_right hx, zero_add]
  rcases x.prop.1.eq_or_lt with h | h
  · have hn : x ∉ regular := fun h' => h'.1.ne h
    simp [profile, ← h, Set.indicator_of_notMem hn]
  rw [Set.indicator_of_mem (show x ∈ regular from ⟨h, he⟩), inverseEnergy,
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr he.le) h.le), line, profile]
  rw [show ν^2 + (1 - x.val) / x.val = (ν^2 * x.val + (1 - x.val)) / x.val by
    field_simp]
  field_simp

theorem curve_split (μ : Spectrum) {ν : ℝ} (hν : 0 < ν) :
    curve μ ν = atom μ + ∫ E, ν^2 / (ν^2 + E^2) ∂remainder μ := by
  have he : Integrable endpoint (μ : Measure Interval) := by
    apply Integrable.of_bound measurable_endpoint.aestronglyMeasurable 1
    exact Eventually.of_forall fun x => by unfold endpoint; split <;> norm_num
  have hf : Integrable (fun x => line ν (inverseEnergy x ^ 2)) (μ : Measure Interval) := by
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold line inverseEnergy; fun_prop) 1 ?_
    refine Eventually.of_forall fun x => ?_
    rw [line, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [curve, profile_split hν, integral_add he (hf.indicator measurable_regular),
    integral_indicator measurable_regular, atom, remainder,
    integral_map measurable_inverseEnergy.aemeasurable
      (by apply Measurable.aestronglyMeasurable; fun_prop)]
  rfl

theorem Represents.decompose {m : ℕ → ℝ} {f : ℝ → ℝ} (h : Represents m f) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto f (𝓝[>] 0) (𝓝 D) ∧
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (Set.Iic 0) = 0 ∧
        ∀ ν : ℝ, 0 < ν → f ν = D + ∫ E, ν^2 / (ν^2 + E^2) ∂μ := by
  obtain ⟨ρ,_,hρ⟩ := h.2
  refine ⟨atom ρ, atom_nonneg ρ, ?_, remainder ρ, by unfold remainder; infer_instance,
    remainder_support ρ, fun ν hν => (hρ ν hν).trans (curve_split ρ hν)⟩
  apply (curve_limit ρ).congr'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact (hρ ν hν).symm

end Bilayer.Ward
