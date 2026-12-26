module

public import Bilayer.Cluster.Cross

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # The star inequality for the contractions

No symmetry constraint is placed on the column being estimated. -/

variable {i : R} {D : Finset R}

omit [Fintype R] [DecidableEq R] in
theorem squared_sum (s : Finset R) (f : R → ℝ) :
    (∑ j ∈ s, f j)^2 ≤ s.card * ∑ j ∈ s, f j ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) f

theorem star_norm (hi : i ∉ D) (f : R → Poly R)
    (hc : ∀ j ∈ D, Clear i (f j) ∧ Clear j (f j)) :
    amp (∑ j ∈ D, metric i j * f j)^2 ≤
      ((D.card : ℝ) + 2) * ∑ j ∈ D, amp (f j)^2 := by
  have hn (j : R) (hj : j ∈ D) : i ≠ j := by rintro rfl; contradiction
  have h (j : R) (hj : j ∈ D) (k : R) (hk : k ∈ D) :
      (form (metric i j * f j) (metric i k * f k)).re ≤
        amp (f j) * amp (f k) + (if k = j then 2 * amp (f j)^2 else 0) := by
    by_cases he : k = j
    · subst k
      rw [ite_eq_left rfl,← amp_sq_eq,metric_sq (hn j hj) (hc j hj).1 (hc j hj).2]
      exact le_of_eq (by ring)
    rw [ite_eq_right he,add_zero]
    exact form_cross_le (hn j hj) (hn k hk) (Ne.symm he) (hc k hk).1 _
  rw [amp_sq_eq,form_sum_left,Complex.re_sum]
  calc
    _ ≤ ∑ j ∈ D, ∑ k ∈ D,
        (amp (f j) * amp (f k) + (if k = j then 2 * amp (f j)^2 else 0)) := by
      refine sum_le_sum fun j hj => ?_
      rw [form_sum_right,Complex.re_sum]
      exact sum_le_sum fun k hk => h j hj k hk
    _ = (∑ j ∈ D, amp (f j))^2 + 2 * ∑ j ∈ D, amp (f j)^2 := by
      rw [sq,sum_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun j hj => by rw [sum_add_distrib,← mul_sum]; simp [hj]
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (squared_sum D _) le_rfl

theorem monogamy (hi : i ∉ D) (x : Poly R) :
    ∑ j ∈ D, amp (tracePair i j x)^2 ≤ ((D.card : ℝ)+2) * amp x^2 := by
  let f := fun j => tracePair i j x
  let y := ∑ j ∈ D, metric i j * f j
  let A := ∑ j ∈ D, amp (f j)^2
  have h₁ : amp y^2 ≤ ((D.card:ℝ)+2) * A := by
    refine star_norm hi f fun j _ => ⟨?_,clear_trace _ _ _⟩
    unfold f
    rw [trace_swap]
    exact clear_trace _ _ _
  have h₂ : A = (form y x).re := by
    unfold A y
    rw [form_sum_left,Complex.re_sum]
    exact sum_congr rfl fun j _ => by rw [form_trace]; exact amp_sq_eq _
  have h₃ : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have h₄ := pow_le_pow_left₀ h₃
    (h₂.le.trans ((Complex.re_le_norm _).trans (form_le _ _))) 2
  rw [mul_pow] at h₄
  change A ≤ _
  rcases h₃.eq_or_lt with h|h
  · rw [← h]; positivity
  apply le_of_mul_le_mul_left _ h
  exact ((sq A).symm.le.trans h₄).trans ((mul_le_mul_of_nonneg_right
    h₁ (sq_nonneg _)).trans_eq (by ring))

theorem sum_traces (hi : i ∉ D) (x : Poly R) :
    ∑ j ∈ D, amp (tracePair i j x) ≤
      Real.sqrt (D.card * ((D.card:ℝ)+2)) * amp x := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (amp_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (squared_sum D _).trans
    ((mul_le_mul_of_nonneg_left (monogamy hi x) (Nat.cast_nonneg _)).trans_eq (by ring))

theorem sum_scattering (hi : i ∉ D) (x : Poly R) :
    ∑ j ∈ D, amp (scatt i j x) ≤
      Real.sqrt (D.card * (2*(D.card:ℝ)+2)) * amp x := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (amp_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  refine (squared_sum D (fun j => amp (scatt i j x))).trans ?_
  rw [sum_congr (s₁:=D) rfl (fun j hj =>
    scatt_sq (show i ≠ j by rintro rfl; contradiction) x),sum_add_distrib,sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (monogamy hi x))
    (Nat.cast_nonneg _)).trans_eq (by ring)

end Bilayer.Triplet.Cluster
