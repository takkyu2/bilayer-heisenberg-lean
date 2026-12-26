module

public import Bilayer.Adjacent.Open

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

theorem vacant_gain (hc : Refined z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∉ M) :
    total (bill z (raised u) i j (trimmed M i j C) Y -
      shiftOut z u i j (Corner.outside M i j) M Y - pairOp z i j Y) +
      (feeOut u (Corner.outside M i j) M Y + vacantLoss v M i Y) ≤
        Spin.toll z u A B M Y i j - freeGain z u A B (degree M i) * total Y := by
  by_cases h0 : degree M i = 0
  · rw [freeGain,ite_eq_left h0,zero_mul,sub_zero]
    exact Paths.vacant hc hn hz hq hu hu' hv hj hy hi hj'
  have h₁ := single_joint (M:=M) hc.1 hn hz hu hj (by rw [degree_insert hj hj']; omega)
  rw [degree_insert hj hj'] at h₁
  have h₂ := hc.1.trimmed_general hn hz hu M (link_symm hj)
  rw [trimmed_swap] at h₂
  have h₃ := hc.1.trimmed_joint hn hz M hj
  have hsav := mul_le_mul_of_nonneg_right (trade_open (u:=u) hz hz'
    ((total_nonneg _).trans h₂) (total_nonneg _) h₁ h₃) (total_nonneg Y)
  rw [le_sub_iff_add_le,add_right_comm,Spin.toll,ite_eq_left hi,ite_eq_right hj']
  let S := Corner.outside M i j \ M
  have hs : S ⊆ links j \ insert i M := spare j M inter_subset_left
  have hs₁ : i ∉ S := fun h => (Finset.mem_sdiff.mp (hs h)).2 (mem_insert_self _ _)
  have hs₂ : j ∉ S := fun h => link_ne (Finset.mem_sdiff.mp (hs h)).1 rfl
  have H := reserve_features hz u (link_ne hj) hs₁ hs₂
  have hE := open_balance hc hn hz hu hv hj hj'
  have hi' : Isotropic (single j i (trimmed M i j C)) := by
    rw [trimmed_swap]; exact hc.1.trimmed_iso _ _ _
  have HH := without_hop hz hq (Nat.cast_nonneg (Corner.outside M i j ∩ M).card) hu hu'
    hv (busy_nonneg (degree M i)) (link_ne hj) (trimmed_vac _ _ _ _)
    le_rfl h₂ le_rfl (balance_le hz (link_ne hj) le_rfl h₂ le_rfl (hc.1.trimmed_iso _ _ _))
    (hc.1.trimmed_iso _ _ _) hi' hE.1 hE.2 H.1 H.2 (reserve_iso_add z u hs₂ hi')
    (hy.filled hi) (hy.clear hj')
  rw [raised_bill,hy.filled hi,hy.clear hj',add_zero,
    sub_right_comm _ ((↑Spin.shift:ℂ) • Y),
    sub_right_comm _ ((↑Spin.shift:ℂ) • Y)]
  refine (add_le_add_left (add_le_add_left (total_sub _ _) _) _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold Spin.shift; norm_num)]
  rw [freeGain,ite_eq_right h0]
  unfold shiftOut vacantLoss feeOut Spin.openPrice singleMax
  linarith only [HH,hsav]

end Bilayer.Triplet.Cluster.Adjacent
