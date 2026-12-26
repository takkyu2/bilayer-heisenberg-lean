module

public import Bilayer.Paths.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Lower bounds for the correction in the five polynomial tests -/

def cut2 : ℕ → ℝ
  | 1 => 41718/10000
  | 2 => 56205/10000
  | 3 => 57694/10000
  | 4 => 53032/10000
  | _ => 0

def debit (Q u v A B : ℝ) (d : ℕ) := Corner.debit Q u A B d - cut2 d * v

variable {v : ℝ}

theorem cut2_le (hv : 0 ≤ v) {d : ℕ} (hd : d ≤ 4) :
    cut2 d * v ≤ gain v d * Real.sqrt ((d:ℝ)*(d+2)) + feeDrop v d := by
  have h₃ := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h (x a : ℝ) (hx : 0 ≤ x) (ha : a^2 ≤ 3*x) :
      a*v ≤ Real.sqrt 3 * Real.sqrt x * v := by
    refine mul_le_mul_of_nonneg_right (le_of_sq_le_sq ?_ (by positivity)) hv
    rw [mul_pow,h₃,Real.sq_sqrt hx]
    exact ha
  interval_cases d <;> norm_num [cut2,gain,feeDrop,freeCount,busyCount,max_def]
  · linarith only [hv,congrArg (fun t : ℝ => t*v) h₃]
  · linarith only [hv,h 8 (489897/100000) (by norm_num) (by norm_num)]
  · linarith only [hv,h 15 (670820/100000) (by norm_num) (by norm_num)]
  linarith only [hv,h 24 (848528/100000) (by norm_num) (by norm_num)]

theorem tight_le (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) :
    reduced z u v A B d ≤ debit (q z) u v A B d + 4*credit (raised u) := by
  rw [reduced,debit]
  linarith only [cut2_le hv hd,Corner.tight_le hz hu ha hb hd]

end Bilayer.Triplet.Cluster.Paths
