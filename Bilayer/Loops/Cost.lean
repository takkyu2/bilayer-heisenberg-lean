module

public import Bilayer.Loops.Gram

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

variable {A : Pairs} {T : Rows} {f : ℕ → R}

theorem one_support (f : ℕ → R) (h : common A T) :
    Lies ((ends A).map f).toFinset (seriesAt f T) := by
  induction T with
  | nil => exact lies_zero _
  | cons e T ih =>
    obtain ⟨c,U⟩ := e
    rw [seriesAt]
    refine Lies.add ?_ (ih h.cons.2)
    have he : ((ends A).map f).toFinset = ((ends U).map f).toFinset := by
      ext x
      simp only [List.mem_toFinset]
      exact (h.cons.1.map f).mem_iff
    rw [he]
    exact (placed _ _).smul _

theorem collapse (h : common A T) (ha : ¬ clearOf f A) :
    seriesAt f T = 0 := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    obtain ⟨c,U⟩ := e
    have hn : chord f U = 0 := by
      by_contra hn
      exact ha ((h.cons.1.map f).nodup_iff.mpr (apart_of_ne hn))
    rw [seriesAt,ih h.cons.2,hn,smul_zero,add_zero]

def ceiling (d : ℕ) (T : Rows) : ℕ :=
  shortRoot ((gram T).natAbs / 3^d) + 1

theorem ceiling_ok (d : ℕ) (T : Rows) : gram T ≤ 3^d * (ceiling d T : ℤ)^2 := by
  have h : (gram T).natAbs / 3^d < (ceiling d T)^2 := by
    rw [ceiling,short_eq]
    exact Nat.lt_succ_sqrt' _
  have h₁ := (Nat.div_lt_iff_lt_mul (by positivity : (0:ℕ) < 3^d)).mp h
  rw [mul_comm] at h₁
  have h₂ : ((gram T).natAbs : ℤ) < 3^d * (ceiling d T : ℤ)^2 := by exact_mod_cast h₁
  omega

theorem total_sq_le (f : ℕ → R) (h : common A T) (d : ℕ) :
    total (seriesAt f T)^2 ≤ 3^d * (ceiling d T : ℝ)^2 := by
  by_cases ha : clearOf f A
  · rw [(one_support f h).total,amp_sq_eq,gram_ok h ha]
    norm_num
    exact_mod_cast ceiling_ok d T
  rw [collapse h ha,total_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

end Bilayer.Triplet.Cluster.Diagram.Loops
