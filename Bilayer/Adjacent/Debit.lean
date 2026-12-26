module

public import Bilayer.Adjacent.Slope

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


/-! # Rational minorants for the trace savings -/

def lower : ℕ → ℝ
  | 2 => 163299/100000
  | 3 => 223606/100000
  | 4 => 282842/100000
  | _ => 0

def debit (Q u v A B : ℝ) (d : ℕ) :=
  Paths.debit Q u v A B d -
    (4-(d:ℝ))*(if d = 0 then 0 else (817/1000+(3*(3*Q*u/4)+A)/(3*Q))*B) -
    lower d*B/(2*Q)

theorem lower_le {d : ℕ} (hd : d ≤ 4) :
    lower d * Real.sqrt 3 ≤ Real.sqrt ((d:ℝ)*(d+2)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  interval_cases d <;> norm_num [lower]

variable {z u A B v : ℝ}

theorem tight_le (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) :
    cost z u v A B d ≤ debit (q z) u v A B d + 4*credit (raised u) := by
  have hr : lower d*B/(2*q z) ≤
      (closePrice z u A B d - traceCap z u A B d)*Real.sqrt ((d:ℝ)*(d+2)) := by
    by_cases ht : 2 ≤ d
    · simp only [traceCap, ite_eq_left ht, closePrice, loadPair, q]
      field_simp
      linarith only [mul_le_mul_of_nonneg_right (lower_le hd) hb]
    · have hl : lower d = 0 := by interval_cases d <;> norm_num [lower] at *
      simp [hl, traceCap, ht]
  rw [cost, debit, freeGain]
  unfold saving singleMax stake
  linarith only [hr,Paths.tight_le hz hu hv ha hb hd]
end Bilayer.Triplet.Cluster.Adjacent
