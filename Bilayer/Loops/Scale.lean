module

public import Bilayer.Loops.Cost

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

variable {A : Pairs} {T : Rows} {f : ℕ → R}

theorem end_count (A : Pairs) : (ends A).length = 2 * A.length := by
  induction A with
  | nil => rfl
  | cons p T ih =>
    cases p
    simp only [ends,List.length_cons,ih]
    omega

theorem chord_scale (n : ℕ) (z : ℝ) (A : Pairs) :
    localVal n z A = ((z:ℂ)^2)^A.length • chord (atPt n) A := by
  induction A with
  | nil => rw [List.length_nil,pow_zero,one_smul]; rfl
  | cons p T ih =>
    obtain ⟨a,b⟩ := p
    change cord z (atPt n a) (atPt n b) * localVal n z T = _
    rw [ih,List.length_cons,pow_succ' _ T.length,chord,cord,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem common_scale (n : ℕ) (z : ℝ) (h : common A T) :
    value n z T = ((z:ℂ)^2)^A.length • seriesAt (atPt n) T := by
  induction T with
  | nil => rw [seriesAt,smul_zero]; rfl
  | cons e T ih =>
    obtain ⟨c,U⟩ := e
    have he : A.length = U.length := by
      have hi := h.cons.1.length_eq
      rw [end_count,end_count] at hi
      omega
    rw [value_cons,ih h.cons.2,seriesAt,smul_add]
    simp only [chord_scale,he,smul_comm (c:ℂ)]

theorem grouped_norm (n : ℕ) (hz : 0 < z) (h : common A T) :
    total (value n z T) ≤ (ceiling A.length T : ℝ) * (3 * q z)^A.length := by
  have hc : total (seriesAt (atPt n) T) ≤ (ceiling A.length T : ℝ)*(Real.sqrt 3)^A.length := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← pow_mul,mul_comm A.length,pow_mul, Real.sq_sqrt (by norm_num),mul_comm]
    exact total_sq_le _ h _
  rw [common_scale n z h,total_smul,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hz]
  refine (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (z^2)^A.length)).trans_eq ?_
  have hi : 3 * q z = z^2 * Real.sqrt 3 := by
    rw [q]
    field_simp
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [hi,mul_pow]
  ring

end Bilayer.Triplet.Cluster.Diagram.Loops
