module

public import Bilayer.Paths.Fee

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # All selected transfers on each side of an internal edge -/

variable {v : ℝ}

theorem split_inner (z u v : ℝ) (i j : Rung n) (M S : Finset (Rung n)) (Y : BellVec n) :
    innerPart z i j (reserve z u j S + select z v i j M) Y =
      innerPart z i j (reserve z u j S) Y + onInside z v M Y i j := by
  rw [innerPart,innerPart,onInside,shiftIn,shiftIn,innerPart,innerPart,select,add_mul,add_mul]

theorem occupied (hc : Refined z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∈ M) :
    total (bill z (raised u) i j (trimmed M i j C) Y - (Spin.adjusted u i j Y + Spin.adjusted u j i Y) -
      (shiftIn z u i j (Corner.inside M i j) M Y + shiftIn z u j i (Corner.inside M j i) M Y) -
      (onInside z v M Y i j + onInside z v M Y j i)) +
      ((feeIn u i j (Corner.inside M i j) M Y + feeIn u j i (Corner.inside M j i) M Y) +
      (occupiedLoss v i j Y + occupiedLoss v j i Y)) ≤
      Spin.toll z u A B M Y i j + Spin.toll z u A B M Y j i := by
  have h₁ := hc.1.trimmed_single hn hz hu M hj
  have h₂ := hc.1.trimmed_single hn hz hu M (link_symm hj)
  rw [insert_eq_of_mem hj'] at h₁
  rw [insert_eq_of_mem hi,trimmed_swap] at h₂
  have h₃ := hc.1.trimmed_joint hn hz M hj
  have h₄ := clean hc hn hz hu hj (spare i M
    (sdiff_subset (s:=links j) (t:=M)))
  have h₅ := clean hc hn hz hu (link_symm hj) (spare j M
    (sdiff_subset (s:=links i) (t:=M)))
  rw [insert_eq_of_mem hj'] at h₄
  rw [insert_eq_of_mem hi,trimmed_swap] at h₅
  rw [add_assoc] at h₄ h₅
  have ht := both_paths hz hu (link_ne hj) (trimmed_vac _ _ _ _) h₁ h₂ h₃
    (balance_le hz (link_ne hj) h₁ h₂ h₃ (hc.1.trimmed_iso _ _ _)) h₄ h₅ (hy.filled hi) (hy.filled hj')
  have hs := mul_le_mul_of_nonneg_right (share_load (a:=room z u A (degree M i))
    (b:=room z u A (degree M j)) (p:=B) z) (total_nonneg (tracePair i j Y))
  have hd := mul_le_mul_of_nonneg_right (drop_share z (room z u A (degree M i))
    (room z u A (degree M j)) B) (total_nonneg Y)
  rw [split_inner,split_inner,add_add_add_comm (innerPart ..),← sub_sub] at ht
  unfold shiftIn feeIn Corner.inside occupiedLoss
  rw [Spin.toll,Spin.toll,ite_eq_left hi,ite_eq_left hj',ite_eq_left hj',ite_eq_left hi,
    trace_swap j i]
  unfold closePrice Spin.samePrice
  linarith only [hs,ht,hd]

end Bilayer.Triplet.Cluster.Paths
