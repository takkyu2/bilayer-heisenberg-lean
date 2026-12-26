module

public import Bilayer.Marker.Offer
public import Bilayer.Adjacent.Directed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

open Spin Corner Paths
variable {f : ℕ → ℝ}

theorem vacant (hc : Grant z u v A B f C) (hn : 0 < n) (hz : 0 < z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∉ M) :
    total (bill z (raised u) i j (trimmed M i j C) Y -
      shiftOut z u i j (Corner.outside M i j) M Y - pairOp z i j Y) +
      (feeOut u (Corner.outside M i j) M Y + vacantLoss v M i Y) ≤
        Spin.toll z u A B M Y i j -
        Adjacent.freeGain z u A B (degree M i) * total Y - f (degree M i) * total Y := by
  have hs := sink_bound hc.1.1 hn hz hu hv hj hj' (hy.filled hi) (hy.clear hj')
  have hd := hc.2 i j hj M hj' Y (hy.filled hi) (hy.clear hj')
  dsimp only at hs hd
  rw [raised_bill,hy.filled hi,hy.clear hj',add_zero,
    sub_right_comm _ ((↑Spin.shift:ℂ) • Y),sub_right_comm _ ((↑Spin.shift:ℂ) • Y)]
  refine (add_le_add_left (total_sub _ _) _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold Spin.shift; norm_num)]
  have he (L E P V : BellVec n) :
      L-E-P = L-P-V + (V-E) := by abel
  rw [he _ _ _ (sink z j i (single j i (trimmed M i j C)*Y))]
  refine (add_le_add_left (add_le_add_left (total_add _ _) _) _).trans ?_
  rw [Spin.toll,ite_eq_left hi,ite_eq_right hj']
  unfold Spin.openPrice
  rw [tariff_eq]
  unfold remnant standard at hd
  linarith only [hd,hs]

end Bilayer.Triplet.Cluster.Marker
