module

public import Bilayer.Cluster.Trace

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # The unrestricted and invariant contraction bounds -/

variable {a b : Color} {i j : R} {x y : Poly R} {M N : Finset R}

theorem form_le (x y : Poly R) : ‖form x y‖ ≤ amp x * amp y := by
  have h := norm_sum_le univ (fun k => conj (x k) * y k)
  simp only [norm_mul,RCLike.norm_conj] at h
  exact h.trans (Real.sum_mul_le_sqrt_mul_sqrt _ (fun k => ‖x k‖) (fun k => ‖y k‖))

theorem amp_trace (h : i ≠ j) (x : Poly R) : amp (tracePair i j x) ≤ Real.sqrt 3 * amp x := by
  let y := tracePair i j x
  have hi : Clear i y := by rw [show y = _ from trace_swap i j x]; exact clear_trace _ _ _
  have hj : Clear j y := clear_trace _ _ _
  have he := metric_sq h hi hj
  have e : amp (metric i j * y) = Real.sqrt 3 * amp y := by
    apply (sq_eq_sq₀ (amp_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (amp_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt (by norm_num),he]
  have h₁ := form_le (metric i j * y) x
  rw [form_trace,show tracePair i j x = y from rfl, form_self,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (amp_nonneg _),e] at h₁
  change amp y ≤ _
  nlinarith [amp_nonneg y,mul_nonneg (Real.sqrt_nonneg 3) (amp_nonneg x)]

theorem amp_orthogonal_sum {ι : Type*} (s : Finset ι) (f : ι → Poly R)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → form (f a) (f b) = 0) :
    amp (∑ a ∈ s, f a)^2 = ∑ a ∈ s, amp (f a)^2 := by
  rw [amp_sq_eq,form_sum_left,Complex.re_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [form_sum_right,sum_eq_single_of_mem a ha,amp_sq_eq]
  exact fun b hb he => h _ ha _ hb (Ne.symm he)

theorem amp_trace_prod_sq (h : i ≠ j) (hM : Lies M x) (hN : Lies N y) (hd : Disjoint M N)
    (hi : Filled i x) (hj : Clear j x) (hi' : Clear i y) (hj' : Filled j y)
    (hx : EvenColors x) (hc : paint x = x) :
    amp (tracePair i j (x*y))^2 = amp x ^ 2 * amp y ^ 2 / 3 := by
  have hd' := hd.mono (erase_subset i M) (erase_subset j N)
  rw [trace_prod h hj hi',amp_orthogonal_sum]
  · calc
      _ = ∑ a ∈ colors, (amp x ^ 2 / 3) * amp (slice j a y)^2 := by
        refine sum_congr rfl fun a ha => ?_
        rw [amp_smul,norm_pol,one_mul,amp_mul (lies_slice hM _ _) (lies_slice hN _ _) hd',
          mul_pow,amp_slice hc hi (mem_colors.mp ha)]
      _ = _ := by rw [← mul_sum, amp_slices hj']; ring
  intro a ha b hb he
  rw [form_smul_left,form_smul_right,form_mul (lies_slice hM _ _) (lies_slice hN _ _)
    (lies_slice hM _ _) (lies_slice hN _ _) hd',
    form_slice_zero hx (mem_colors.mp ha) (mem_colors.mp hb) he,zero_mul,mul_zero,mul_zero]

theorem amp_trace_prod (h : i ≠ j) (hM : Lies M x) (hN : Lies N y) (hd : Disjoint M N)
    (hi : Filled i x) (hj : Clear j x) (hi' : Clear i y) (hj' : Filled j y)
    (hx : EvenColors x) (hc : paint x = x) :
    amp (tracePair i j (x*y)) = (Real.sqrt 3 / 3) * amp x * amp y := by
  apply (sq_eq_sq₀ (amp_nonneg _) (mul_nonneg
    (mul_nonneg (by positivity) (amp_nonneg _)) (amp_nonneg _))).mp
  rw [amp_trace_prod_sq h hM hN hd hi hj hi' hj' hx hc,mul_pow,mul_pow,div_pow,
    Real.sq_sqrt (by norm_num)]
  ring

theorem form_sub_left (x y w : Poly R) : form (x-y) w = form x w - form y w := by
  simp [form,sub_mul,sum_sub_distrib]

theorem form_sub_right (x y w : Poly R) : form x (y-w) = form x y - form x w := by
  simp [form,mul_sub,sum_sub_distrib]

theorem scatter_sq (h : i ≠ j) (x : Poly R) :
    amp (x - metric i j * tracePair i j x)^2 = amp x^2 + amp (tracePair i j x)^2 := by
  let y := tracePair i j x
  have hi : Clear i y := by rw [show y = _ from trace_swap i j x]; exact clear_trace _ _ _
  have hj : Clear j y := clear_trace _ _ _
  have h₁ : form (metric i j * y) x = form y y := form_trace _ _ _ _
  have h₂ : form x (metric i j * y) = form y y := by
    rw [form_comm,h₁,← form_comm]
  change amp (x - metric i j * y)^2 = amp x ^ 2 + amp y ^ 2
  rw [amp_sq_eq,form_sub_left,form_sub_right,form_sub_right,h₁,h₂,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,← amp_sq_eq,← amp_sq_eq,← amp_sq_eq,metric_sq h hi hj]
  ring

end Bilayer.Triplet.Cluster
