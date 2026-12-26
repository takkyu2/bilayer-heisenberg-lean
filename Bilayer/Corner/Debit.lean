module

public import Bilayer.Corner.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Rational refund in the polynomial test -/

def cut : ℕ → ℝ
  | 1 => 7/16
  | 2 => 3572/10000
  | _ => 0

def debit (Q u A B : ℝ) (d : ℕ) := Spin.debit Q u A B d - cut d * u

theorem cut_le (hu : 0 ≤ u) {d : ℕ} (hd : d ≤ 4) :
    cut d * u ≤ rebate u d * Real.sqrt ((d:ℝ)*(d+2)) := by
  have h₃ := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have h₈ := Real.sq_sqrt (show (0:ℝ) ≤ 8 by norm_num)
  have hq : (48989:ℝ)/10000 ≤ Real.sqrt 3 * Real.sqrt 8 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,h₃,h₈]
    norm_num
  interval_cases d <;> norm_num [cut,rebate,unitCost]
  · linarith only [congrArg (fun t : ℝ => t*u) h₃]
  linarith only [hu,mul_le_mul_of_nonneg_right hq hu]

theorem tight_le (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    {d : ℕ} (hd : d ≤ 4) :
    bound z u A B d ≤ debit (q z) u A B d + 4*credit (raised u) := by
  rw [bound,debit]
  linarith only [cut_le hu hd,Spin.tight_le hz hu ha hb hd]

end Bilayer.Triplet.Cluster.Corner
