module

public import Bilayer.Tight.Both

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}

/-! # Accounting for the nearest pair and the two available neighbourhoods -/

def openPrice (z u A B : ℝ) (d : ℕ) :=
  let x := room z u A (d+1)
  let y := singleMax z u A
  reducedFree z u x y B (dropPair z x y B)

def closePrice (z u A B : ℝ) (d : ℕ) :=
  loadPair (room z u A d) (room z u A d) B / (4*z^2)

def samePrice (z u A B : ℝ) (d : ℕ) :=
  (dropPair z (room z u A d) (room z u A d) B + credit u + portion u/2) / 2

def tight (z u A B : ℝ) (d : ℕ) :=
  (4-(d:ℝ))*openPrice z u A B d +
  (1-portion u) * (Real.sqrt (d * (2*(d:ℝ)+2))/4) +
  closePrice z u A B d * Real.sqrt (d*((d:ℝ)+2)) +
  (d:ℝ)*samePrice z u A B d

def toll (z u A B : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then (1-portion u)/4 * total (scatt i j Y) +
      closePrice z u A B (degree M i) * total (tracePair i j Y) +
      samePrice z u A B (degree M i) * total Y
    else openPrice z u A B (degree M i) * total Y
  else 0

theorem Control.one_toll (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∉ M) :
    total (bill z u i j (trimmed M i j C) Y) ≤ toll z u A B M Y i j := by
  have h₁ := hc.trimmed_single hn hz hu M hj
  rw [degree_insert hj hj'] at h₁
  have h₂ := hc.trimmed_general hn hz hu M (link_symm hj)
  rw [trimmed_swap] at h₂
  have h₃ := hc.trimmed_joint hn hz M hj
  rw [toll,ite_eq_left hi,ite_eq_right hj']
  exact reduced_single hz hu hu' (link_ne hj) (trimmed_vac _ _ _ _) h₁ h₂ h₃
    (balance_le hz (link_ne hj) h₁ h₂ h₃ (hc.trimmed_iso _ _ _))
    (hc.trimmed_iso _ _ _) (by rw [trimmed_swap]; exact hc.trimmed_iso _ _ _) (hy.filled hi) (hy.clear hj')

theorem Control.both_toll (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hu' : u ≤ 1) (hj : j ∈ links i)
    (hy : Lies M Y) (hi : i ∈ M) (hj' : j ∈ M) :
    total (bill z u i j (trimmed M i j C) Y) ≤ toll z u A B M Y i j + toll z u A B M Y j i := by
  have h₁ := hc.trimmed_single hn hz hu M hj
  have h₂ := hc.trimmed_single hn hz hu M (link_symm hj)
  rw [insert_eq_of_mem hj'] at h₁
  rw [insert_eq_of_mem hi,trimmed_swap] at h₂
  have h₃ := hc.trimmed_joint hn hz M hj
  have ht := reduced_internal hz hu hu' (link_ne hj) (trimmed_vac _ _ _ _) h₁ h₂ h₃
    (balance_le hz (link_ne hj) h₁ h₂ h₃ (hc.trimmed_iso _ _ _)) (hy.filled hi) (hy.filled hj')
  have hs := mul_le_mul_of_nonneg_right (share_load (a:=room z u A (degree M i))
    (b:=room z u A (degree M j)) (p:=B) z) (total_nonneg (tracePair i j Y))
  have hd := mul_le_mul_of_nonneg_right (drop_share z (room z u A (degree M i))
    (room z u A (degree M j)) B) (total_nonneg Y)
  rw [toll,toll,ite_eq_left hi,ite_eq_left hj',ite_eq_left hj',ite_eq_left hi,
    scatt_swap j i,trace_swap j i]
  unfold closePrice samePrice
  linarith only [hs,ht,hd]

end Bilayer.Triplet.Cluster
