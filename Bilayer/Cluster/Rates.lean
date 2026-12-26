module

public import Bilayer.Cluster.Room

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Allocation of an internal edge to its two endpoints -/

def singleMax (z u A : ℝ) := 3 * stake z u + A
def fullMax (z u B : ℝ) := stake z u + B
def balanceMax (z u A B : ℝ) := dropPair z (singleMax z u A) (singleMax z u A) B

def freePrice (z u A B : ℝ) (d : ℕ) :=
  free z u (room z u A (d+1)) (singleMax z u A) (fullMax z u B) (balanceMax z u A B)

def tracePrice (z u A B : ℝ) (d : ℕ) :=
  loadPair (room z u A d) (room z u A d) (fullMax z u B) / (4*z^2)

def localPrice (z u A B : ℝ) := (balanceMax z u A B + credit u) / 2

def price (z u A B : ℝ) (d : ℕ) :=
  (4-(d:ℝ))*freePrice z u A B d +
  Real.sqrt (d * (2*(d:ℝ)+2))/4 +
  tracePrice z u A B d * Real.sqrt (d*((d:ℝ)+2)) +
  (d:ℝ)*localPrice z u A B

def fee (z u A B : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then 1/4 * total (scatt i j Y) +
      tracePrice z u A B (degree M i) * total (tracePair i j Y) +
      localPrice z u A B * total Y
    else freePrice z u A B (degree M i) * total Y
  else 0

theorem scatt_swap (i j : Rung n) (Y : BellVec n) : scatt i j Y = scatt j i Y := by
  rw [scatt_apply,scatt_apply,Equiv.swap_comm,metric_swap,trace_swap]

variable {C Y : BellVec n}

theorem Control.trimmed_full (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (M : Finset (Rung n)) (hj : j ∈ links i) :
    total (joint i j (trimmed M i j C)) ≤ fullMax z u B := by
  have hb := hc.trimmed_joint hn hz M hj
  have he := total_sub (joint i j (trimmed M i j C) + deposit z u i j) (deposit z u i j)
  rw [add_sub_cancel_right,deposit_total hz hu (link_ne hj)] at he
  exact he.trans ((add_le_add hb le_rfl).trans_eq (add_comm ..))

theorem Control.trimmed_balance (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (M : Finset (Rung n)) (hj : j ∈ links i) :
    total (balance z u i j (trimmed M i j C)) ≤ balanceMax z u A B :=
  balance_le hz (link_ne hj) (hc.trimmed_general hn hz hu M hj)
    (by rw [trimmed_swap]; exact hc.trimmed_general hn hz hu M (link_symm hj))
    (hc.trimmed_joint hn hz M hj) (hc.trimmed_iso _ _ _)

theorem Control.free_edge (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∉ M) :
    total (bill z u i j (trimmed M i j C) Y) ≤ fee z u A B M Y i j := by
  have h₁ := hc.trimmed_single hn hz hu M hj
  rw [degree_insert hj hj'] at h₁
  rw [fee,ite_eq_left hi,ite_eq_right hj']
  exact bill_single hz hu (link_ne hj) (trimmed_vac _ _ _ _) h₁
    (by rw [trimmed_swap]; exact hc.trimmed_general hn hz hu M (link_symm hj))
    (hc.trimmed_full hn hz hu M hj) (hc.trimmed_balance hn hz hu M hj)
    (hc.trimmed_iso _ _ _) (by rw [trimmed_swap]; exact hc.trimmed_iso _ _ _) (hy.filled hi) (hy.clear hj')

theorem share_load {a b p : ℝ} (z : ℝ) :
    loadPair a b p * (1/(2*z^2)) ≤
      loadPair a a p / (4*z^2) + loadPair b b p / (4*z^2) := by
  have he : (loadPair a b p) * 2 ≤ loadPair a a p + loadPair b b p := by
    unfold loadPair
    nlinarith [sq_nonneg (a-b)]
  exact le_trans (le_of_eq (by ring : loadPair a b p * (1/(2*z^2)) =
    loadPair a b p * 2 * (1/(4*z^2)))) ((mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ 1/(4*z^2))).trans_eq (by ring))

theorem Control.both_edge (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∈ M) :
    total (bill z u i j (trimmed M i j C) Y) ≤ fee z u A B M Y i j + fee z u A B M Y j i := by
  have h₁ := hc.trimmed_single hn hz hu M hj
  have h₂ := hc.trimmed_single hn hz hu M (link_symm hj)
  rw [insert_eq_of_mem hj'] at h₁
  rw [insert_eq_of_mem hi,trimmed_swap] at h₂
  have ht := bill_internal hz hu (link_ne hj) (trimmed_vac _ _ _ _) h₁ h₂
    (hc.trimmed_full hn hz hu M hj) (hc.trimmed_balance hn hz hu M hj) (hy.filled hi) (hy.filled hj')
  have hs := mul_le_mul_of_nonneg_right (share_load (a:=room z u A (degree M i))
    (b:=room z u A (degree M j)) (p:=fullMax z u B) z) (total_nonneg (tracePair i j Y))
  rw [fee,fee,ite_eq_left hi,ite_eq_left hj',ite_eq_left hj',ite_eq_left hi,
    scatt_swap j i,trace_swap j i]
  unfold tracePrice localPrice
  linarith only [hs,ht]

theorem Control.edge (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hy : Lies M Y) :
    total (bill z u i j (jet i j C) Y) ≤ fee z u A B M Y i j + fee z u A B M Y j i := by
  have he : bill z u i j (jet i j C) Y = bill z u i j (trimmed M i j C) Y :=
    bill_prune hz (link_ne hj) (by simp) (by simp)
      (fun _ hk => hy.filled (mem_erase.mp (mem_erase.mp hk).2).2) _ _
  rw [he]
  by_cases hi : i ∈ M
  · by_cases hj' : j ∈ M
    · exact hc.both_edge hn hz hu hj hy hi hj'
    rw [show fee z u A B M Y j i = 0 by simp [fee,hj'],add_zero]
    exact hc.free_edge hn hz hu hj hy hi hj'
  by_cases hj' : j ∈ M
  · rw [show fee z u A B M Y i j = 0 by simp [fee,hi],zero_add,bill_swap (link_ne hj),trimmed_swap]
    exact hc.free_edge hn hz hu (link_symm hj) hy hj' hi
  simp only [fee,ite_eq_right hi,ite_eq_right hj',add_zero,bill_eq,
    (pair_local hz i j).fluct_vanish (hy.clear hi) (hy.clear hj') _,
    show hit i Y = 0 from hy.clear hi,show hit j Y = 0 from hy.clear hj',
    smul_zero,sub_zero,total_zero,le_refl]

end Bilayer.Triplet.Cluster
