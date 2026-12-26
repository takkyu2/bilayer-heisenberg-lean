module

public import Bilayer.Interior.Side.Count

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Corner Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

theorem redistribution (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hy : Lies M Y) (hi : i ∈ M) :
    total (∑ j ∈ links i, Corner.move z u M Y i j) +
      adjust u (degree M i) * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) ≤
      (∑ j ∈ links i, Corner.fee u M Y i j) + correction u (degree M i) * total Y +
        incoming u M Y i - outgoing u M Y i := by
  rw [sum_move z u _ hi,sum_fee u _ hi,adjust,sub_mul,← add_sub_assoc,outgoing]
  refine sub_le_sub ?_ le_rfl
  refine (add_le_add (total_sum ..) (faces hn hu hy)).trans ?_
  rw [← add_assoc,← sum_add_distrib,add_right_comm _ (correction _ _ * _),
    incoming,← sum_add_distrib]
  refine add_le_add (sum_le_sum fun j hj => ?_) le_rfl
  refine le_trans ?_ (add_le_add le_rfl (neighbours hu Y hi hj))
  rw [← sum_add_distrib]
  refine (add_le_add (total_sum _ _) le_rfl).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hk => single hz hu hy hi hj hk

end Bilayer.Triplet.Cluster.Interior.Side
