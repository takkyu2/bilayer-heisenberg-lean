module

public import Bilayer.Corner.Charge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Charges before pairing the two routes -/

theorem one_charge (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∉ M) :
    total (bill z (raised u) i j (trimmed M i j C) Y -
      shiftOut z u i j (outside M i j) M Y) + feeOut u (outside M i j) M Y ≤ Spin.toll z u A B M Y i j := by
  have h₁ := hc.trimmed_single hn hz hu M hj
  rw [degree_insert hj hj'] at h₁
  have h₂ := hc.trimmed_general hn hz hu M (link_symm hj)
  rw [trimmed_swap] at h₂
  have h₃ := hc.trimmed_joint hn hz M hj
  rw [Spin.toll,ite_eq_left hi,ite_eq_right hj']
  let S := outside M i j \ M
  have hs : S ⊆ links j \ insert i M := spare j M inter_subset_left
  have hs₁ : i ∉ S := fun h => (Finset.mem_sdiff.mp (hs h)).2 (mem_insert_self _ _)
  have hs₂ : j ∉ S := fun h => link_ne (Finset.mem_sdiff.mp (hs h)).1 rfl
  have H := reserve_features hz u (link_ne hj) hs₁ hs₂
  have hE := balance_free hc hn hz hu hj M
  have hi' : Isotropic (single j i (trimmed M i j C)) := by
    rw [trimmed_swap]; exact hc.trimmed_iso _ _ _
  have HH := open_edge hz hq (Nat.cast_nonneg (outside M i j ∩ M).card) hu hu' (link_ne hj) (trimmed_vac _ _ _ _)
    h₁ h₂ h₃ (balance_le hz (link_ne hj) h₁ h₂ h₃ (hc.trimmed_iso _ _ _))
    (hc.trimmed_iso _ _ _) hi' hE.1 hE.2 H.1 H.2 (reserve_iso_add z u hs₂ hi')
    (hy.filled hi) (hy.clear hj')
  rw [raised_bill,hy.filled hi,hy.clear hj',add_zero,sub_right_comm]
  refine (add_le_add_left (total_sub _ _) _).trans ?_
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold Spin.shift; norm_num)]
  unfold shiftOut feeOut Spin.openPrice singleMax
  linarith only [HH]

theorem both_charge (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∈ M) :
    total (bill z (raised u) i j (trimmed M i j C) Y - (Spin.adjusted u i j Y + Spin.adjusted u j i Y) -
      (shiftIn z u i j (inside M i j) M Y + shiftIn z u j i (inside M j i) M Y)) +
      (feeIn u i j (inside M i j) M Y + feeIn u j i (inside M j i) M Y) ≤
      Spin.toll z u A B M Y i j + Spin.toll z u A B M Y j i := by
  have h₁ := hc.trimmed_single hn hz hu M hj
  have h₂ := hc.trimmed_single hn hz hu M (link_symm hj)
  rw [insert_eq_of_mem hj'] at h₁
  rw [insert_eq_of_mem hi,trimmed_swap] at h₂
  have h₃ := hc.trimmed_joint hn hz M hj
  have h₄ := trimmed_reserve hc hn hz hu hj (spare i M
    (sdiff_subset (s:=links j) (t:=M)))
  have h₅ := trimmed_reserve hc hn hz hu (link_symm hj) (spare j M
    (sdiff_subset (s:=links i) (t:=M)))
  rw [insert_eq_of_mem hj'] at h₄
  rw [insert_eq_of_mem hi,trimmed_swap] at h₅
  have ht := both_edge hz hu (link_ne hj) (trimmed_vac _ _ _ _) h₁ h₂ h₃
    (balance_le hz (link_ne hj) h₁ h₂ h₃ (hc.trimmed_iso _ _ _)) h₄ h₅ (hy.filled hi) (hy.filled hj')
  have hs := mul_le_mul_of_nonneg_right (share_load (a:=room z u A (degree M i))
    (b:=room z u A (degree M j)) (p:=B) z) (total_nonneg (tracePair i j Y))
  have hd := mul_le_mul_of_nonneg_right (drop_share z (room z u A (degree M i))
    (room z u A (degree M j)) B) (total_nonneg Y)
  unfold shiftIn feeIn inside
  rw [Spin.toll,Spin.toll,ite_eq_left hi,ite_eq_left hj',ite_eq_left hj',ite_eq_left hi,
    trace_swap j i]
  unfold closePrice Spin.samePrice
  linarith only [hs,ht,hd]

end Bilayer.Triplet.Cluster.Corner
