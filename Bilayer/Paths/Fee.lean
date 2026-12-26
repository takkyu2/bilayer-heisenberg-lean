module

public import Bilayer.Paths.Both
public import Bilayer.Paths.Routes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Subtracting absent secondary moves also on open bonds -/

variable {v : ℝ}

def occupiedLoss (v : ℝ) (i j : Rung n) (Y : BellVec n) :=
  5*(Real.sqrt 3*v/8) * total (tracePair i j Y)

def vacantLoss (v : ℝ) (M : Finset (Rung n)) (i : Rung n) (Y : BellVec n) :=
  (1/2 + busyCount (degree M i)*(7*v/32)) * total Y

theorem busy_nonneg (d : ℕ) : 0 ≤ busyCount d :=
  add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)

theorem open_balance (hc : Refined z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (hj : j ∈ links i) (hm : j ∉ M) :
    let T := Corner.outside M i j
    let x := single j i (trimmed M i j C)
    total x ≤ singleMax z u A - (T ∩ M).card*stake z u - busyCount (degree M i)*stake z v ∧
    total (x + reserve z u j (T \ M)) ≤
      singleMax z u A - (((T \ M).card:ℝ)+(T ∩ M).card)*stake z u - busyCount (degree M i)*stake z v := by
  let T := Corner.outside M i j
  have ht : (T ∩ M).card + (1:ℝ) ≤ degree (insert i M) j :=
    Corner.blocked M (link_symm hj) inter_subset_left
  have h₀ := blocked_le (S:=∅) hc hn hz hu hv hj hm (empty_subset _)
  simp only [reserve,sum_empty,add_zero,card_empty,Nat.cast_zero,zero_mul,sub_zero] at h₀
  have h₁ := blocked_le hc hn hz hu hv hj hm
    (spare j M (inter_subset_left (s₁:=links i) (s₂:=M)))
  have hh := mul_le_mul_of_nonneg_right ht (stake_nonneg hz hu)
  dsimp only
  unfold singleMax Corner.outside
  dsimp only [T,Corner.outside] at hh
  unfold room at h₀ h₁
  constructor
  · linarith only [h₀,hh]
  linarith only [h₁,hh]

theorem vacant (hc : Refined z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∉ M) :
    total (bill z (raised u) i j (trimmed M i j C) Y -
      shiftOut z u i j (Corner.outside M i j) M Y - pairOp z i j Y) +
      (feeOut u (Corner.outside M i j) M Y + vacantLoss v M i Y) ≤ Spin.toll z u A B M Y i j := by
  have h₁ := hc.1.trimmed_single hn hz hu M hj
  rw [degree_insert hj hj'] at h₁
  have h₂ := hc.1.trimmed_general hn hz hu M (link_symm hj)
  rw [trimmed_swap] at h₂
  have h₃ := hc.1.trimmed_joint hn hz M hj
  rw [Spin.toll,ite_eq_left hi,ite_eq_right hj']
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
    h₁ h₂ h₃ (balance_le hz (link_ne hj) h₁ h₂ h₃ (hc.1.trimmed_iso _ _ _))
    (hc.1.trimmed_iso _ _ _) hi' hE.1 hE.2 H.1 H.2 (reserve_iso_add z u hs₂ hi')
    (hy.filled hi) (hy.clear hj')
  rw [raised_bill,hy.filled hi,hy.clear hj',add_zero,
    sub_right_comm _ ((↑Spin.shift:ℂ) • Y),
    sub_right_comm _ ((↑Spin.shift:ℂ) • Y)]
  refine (add_le_add_left (total_sub _ _) _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold Spin.shift; norm_num)]
  unfold shiftOut vacantLoss feeOut Spin.openPrice singleMax
  linarith only [HH]

end Bilayer.Triplet.Cluster.Paths
