module

public import Bilayer.Adjacent.Closed
public import Bilayer.Interior.Trade
public import Bilayer.Adjacent.Vacant
public import Bilayer.Paths.Closed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Adjacent Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # Prices on a directed edge with an additional occupied neighbour -/

def internal (z u A B : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then boundary z u A B (degree M i) * total (tracePair i j Y) +
      Spin.samePrice z u A B (degree M i) * total Y
    else (Spin.openPrice z u A B (degree M i)+Spin.shift) * total Y -
      freeGain z u A B (degree M i) * total Y
  else 0

theorem occupied_bound (hc : Compatible z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∈ M) :
    total (bill z (raised u) i j (trimmed M i j C) Y - (Spin.adjusted u i j Y + Spin.adjusted u j i Y) -
      (shiftIn z u i j (Corner.inside M i j) M Y + shiftIn z u j i (Corner.inside M j i) M Y) -
      (onInside z v M Y i j + onInside z v M Y j i)) +
      ((feeIn u i j (Corner.inside M i j) M Y + feeIn u j i (Corner.inside M j i) M Y) +
      (occupiedLoss v i j Y + occupiedLoss v j i Y)) ≤
      internal z u A B M Y i j + internal z u A B M Y j i := by
  have h₀ := funded hc hn hz hu hj hj' (spare i M
    (sdiff_subset (s:=links j) (t:=M)))
  have h₀' := funded hc hn hz hu (link_symm hj) hi (spare j M
    (sdiff_subset (s:=links i) (t:=M)))
  dsimp only at h₀ h₀'
  rw [trimmed_swap, joint_symm (trimmed_vac M i j C),deposit_swap (link_ne hj).symm] at h₀'
  obtain ⟨h₁,h₄⟩ := h₀
  obtain ⟨h₂,h₅⟩ := h₀'
  have h₃ := hc.1.1.trimmed_joint hn hz M hj
  let H := total (joint i j (trimmed M i j C) + deposit z u i j)
  have ht := occupied_pair hz hu (link_ne hj) (trimmed_vac _ _ _ _) h₁ h₂ le_rfl
    (hc.1.1.trimmed_iso _ _ _) (by rw [trimmed_swap]; exact hc.1.1.trimmed_iso ..)
    h₄ h₅ hy hi hj'
  have hs := mul_le_mul_of_nonneg_right
    (share (a:=singleCap z u A H (degree M i))
      (b:=singleCap z u A H (degree M j)) (p:=H) z) (total_nonneg (tracePair i j Y))
  have hd := mul_le_mul_of_nonneg_right (drop_share z (singleCap z u A H (degree M i))
    (singleCap z u A H (degree M j)) H) (total_nonneg Y)
  have h₆ := Interior.trade_closed hz (total_nonneg _) h₃ ((total_nonneg _).trans h₁)
    (total_nonneg _) (total_nonneg _) (trace_le hj hy)
  have h₇ := Interior.trade_closed hz (total_nonneg _) h₃ ((total_nonneg _).trans h₂)
    (total_nonneg _) (total_nonneg _) (trace_le hj hy)
  rw [split_inner,split_inner,add_add_add_comm (innerPart ..),← sub_sub] at ht
  unfold shiftIn feeIn Corner.inside occupiedLoss
  rw [internal,internal,ite_eq_left hi,ite_eq_left hj',ite_eq_left hj',ite_eq_left hi,
    trace_swap j i]
  dsimp only [H] at hs hd h₆ h₇
  linarith only [hs,ht,hd,h₆,h₇]

end Bilayer.Triplet.Cluster.Interior
