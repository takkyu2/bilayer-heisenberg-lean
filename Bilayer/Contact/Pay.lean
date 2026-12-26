module

public import Bilayer.Contact.Triple

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths

open Counted
variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t G K : ℝ}


theorem pay_three (hm : M.card = 3) (c : ℕ → ℝ) {P Q x : ℝ}
    (h : ∀ d ≤ 2, c d ≤ P + x)
    (h' : ∀ d ≤ 2, d ≠ 1 → c d ≤ Q + x) :
    ∑ i ∈ M, c (degree M i) ≤ (2*P + Q) + 3*x := by
  obtain ⟨i,hi,hne⟩ := odd_star hm
  rw [← add_sum_erase _ _ hi]
  have ht : ∑ j ∈ M.erase i, c (degree M j) ≤ ∑ _j ∈ M.erase i, (P+x) := by
    apply sum_le_sum
    intro j hj
    apply h
    have hh := degree_lt (mem_erase.mp hj).2
    omega
  rw [sum_const,card_erase_of_mem hi,hm] at ht
  norm_num at ht
  have hd := degree_lt hi
  linarith only [ht,h' _ (by omega : degree M i ≤ 2) hne]

theorem triple_support (hc : Grant z u v A B f C) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    {P Q : ℝ} (hk : 2*P+Q ≤ 2*G+K)
    (h : ∀ d ≤ 2, cost z u v A B f d ≤ P + 4*credit (raised u))
    (h' : ∀ d ≤ 2, d ≠ 1 → cost z u v A B f d ≤ Q + 4*credit (raised u))
    (hm : M.card = 3) (hy : Lies M Y) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G+4*credit (raised u)) * (M.card:ℝ) * total Y := by
  have hh := (total_strip _).trans (fixed hc hn hz hz' hq hu hu' hv hv' ha hb hy)
  rw [← sum_mul] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_right (pay_three hm _ h h') (total_nonneg Y))
  rw [hm]
  push_cast
  linarith only [he,mul_le_mul_of_nonneg_right hk (total_nonneg Y)]

end Bilayer.Triplet.Cluster.Marker
