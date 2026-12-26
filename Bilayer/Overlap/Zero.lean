module

public import Bilayer.Overlap.Gram

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j k l : R} {x y : Poly R} {z : ℝ}

/-! # Endpoint identifications after wrapping a diagram -/

theorem metric_zero (i : R) : metric i i = 0 := by simpa [cord] using cord_self i 1

theorem two_zero (h : ¬ apart i j k l) : two i j k l = 0 := by
  by_cases e : i = j
  · simp [two,e,metric_zero]
  by_cases f : k = l
  · simp [two,f,metric_zero]
  apply (lies_metric i j).mul_zero (lies_metric k l)
  intro hd
  have ht := disjoint_left.mp hd
  exact h ⟨e,fun hij => ht (show i ∈ ({i,j}:Finset R) by simp) (by simp [hij]),
    fun hij => ht (show i ∈ ({i,j}:Finset R) by simp) (by simp [hij]),
    fun hij => ht (show j ∈ ({i,j}:Finset R) by simp) (by simp [hij]),
    fun hij => ht (show j ∈ ({i,j}:Finset R) by simp) (by simp [hij]),f⟩

theorem joined_zero (h : ¬ apart i j k l) (a b c : ℤ) : joined i j k l a b c = 0 := by
  simp only [joined,two_zero h,two_zero (mt apart.rotate h),
    two_zero (mt (fun e : apart i l j k => e.rotate.exchange) h),smul_zero,add_zero]

theorem joined_le (i j k l : R) {a b c : ℤ} {p : ℕ} (h : quad a b c ≤ 3*(p:ℤ)^2) :
    total (joined i j k l a b c) ≤ 3 * (p:ℝ) := by
  by_cases hi : apart i j k l
  · have h₁ : (quad a b c : ℝ) ≤ 3 * (p:ℝ)^2 := by exact_mod_cast h
    apply le_of_sq_le_sq _ (by positivity)
    rw [joined_sq hi]
    linarith
  rw [joined_zero hi,total_zero]
  positivity

theorem scaled_le (i j k l : R) (z : ℝ) {a b c : ℤ} {p : ℕ}
    (h : quad a b c ≤ 3*(p:ℤ)^2) :
    total ((z:ℂ)^4 • joined i j k l a b c) ≤ (p:ℝ) * (3*q z)^2 := by
  rw [total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,show |z|^4 = z^4 by
    rw [show 4 = 2*2 from rfl,pow_mul,sq_abs,← pow_mul]]
  apply (mul_le_mul_of_nonneg_left (joined_le i j k l h) (by positivity : 0 ≤ z^4)).trans_eq
  rw [mul_pow (3:ℝ),q,div_pow,Real.sq_sqrt (by norm_num)]
  ring

end Bilayer.Triplet.Cluster.Diagram.Overlap
