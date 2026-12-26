module

public import Bilayer.Paths.Price

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Summing the extra savings over a star -/

variable {v : ℝ}

theorem benefit_floor (hv : 0 ≤ v) (M : Finset (Rung n)) (i : Rung n) (Y : BellVec n) :
    7*v/64 * (2*Real.sqrt 3 * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) -
      (degree M i:ℝ)*(3*total Y)) ≤ ∑ j ∈ links i ∩ M, benefit v i j Y := by
  rw [degree,← nsmul_eq_mul,← sum_const,mul_sum,← sum_sub_distrib,mul_sum]
  exact sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

theorem movement (hn : 0 < n) (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (hy : Lies M Y) (hi : i ∈ M) :
    total (∑ j ∈ links i, route z v M Y i j) +
      gain v (degree M i) * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) +
      feeDrop v (degree M i) * total Y ≤ ∑ j ∈ links i, loss v M Y i j := by
  have hr := route_cost hn hz hv hv' hy hi
  have hb := mul_le_mul_of_nonneg_left (benefit_floor hv M i Y) (degree_aux hn M i)
  simp only [loss,ite_eq_left hi]
  rw [sum_ite,← sdiff_eq_filter,show (links i).filter (· ∈ M) = links i ∩ M by ext; simp,
    sum_const,nsmul_eq_mul,free_number hn]
  simp only [occupiedLoss,vacantLoss,← mul_sum,gain,feeDrop]
  linarith only [hr,hb]

end Bilayer.Triplet.Cluster.Paths
