module

public import Bilayer.Marker.Improved
public import Bilayer.Adjacent.Root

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

def leftover (z u v A B : ℝ) (f : ℕ → ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  Adjacent.leftover z u v A B M Y i j -
    if i ∈ M ∧ j ∉ M then f (degree M i) * total Y else 0

theorem remains (hc : Grant z u v A B f C)
    (hn : 0 < n) (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hq : 2/9 ≤ q z) (hu : 0 ≤ u)
    (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hj : j ∈ links i) (hy : Lies M Y) :
    total (bill z (raised u) i j (jet i j C) Y - (Paths.carry z u v M Y i j + Paths.carry z u v M Y j i)) ≤
      leftover z u v A B f M Y i j + leftover z u v A B f M Y j i := by
  have hx := Adjacent.remains hc.1 hn hz hz' hq hu hu' hv hj hy
  have he : bill z (raised u) i j (jet i j C) Y = bill z (raised u) i j (trimmed M i j C) Y :=
    bill_prune hz (link_ne hj) (by simp) (by simp)
      (fun _ hk => hy.filled (mem_erase.mp (mem_erase.mp hk).2).2) _ _
  unfold leftover
  by_cases hi : i ∈ M <;> by_cases h : j ∈ M
  · simpa [hi,h] using hx
  · rw [he]
    have ht := vacant hc hn hz hu hv hj hy hi h
    simp only [Adjacent.leftover,Adjacent.priced,Spin.toll,Paths.carry,Corner.move,Corner.fee,Paths.loss,
      Paths.route,keep,hi,h,not_false_eq_true,and_self,false_and,↓reduceIte,zero_add,add_zero,sub_zero,
      sub_add_eq_sub_sub] at ht ⊢
    linarith only [ht]
  · rw [he,bill_swap (link_ne hj),trimmed_swap]
    have ht := vacant hc hn hz hu hv (link_symm hj) hy h hi
    simp only [Adjacent.leftover,Adjacent.priced,Spin.toll,Paths.carry,Corner.move,Corner.fee,Paths.loss,
      Paths.route,keep,hi,h,not_false_eq_true,and_self,false_and,↓reduceIte,zero_add,add_zero,sub_zero,
      sub_add_eq_sub_sub] at ht ⊢
    linarith only [ht]
  simpa [hi,h] using hx

def cost (z u v A B : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  Adjacent.cost z u v A B d - (4-d:ℝ)*f d

theorem price_star (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hy : Lies M Y) (hi : i ∈ M) :
    (∑ j ∈ links i, leftover z u v A B f M Y i j) + total (∑ j ∈ links i, Paths.carry z u v M Y i j) ≤
      cost z u v A B f (degree M i) * total Y := by
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,← degree,Nat.cast_sub (degree_le hn M i)]
    norm_num
  simp only [leftover,hi,true_and,sum_sub_distrib]
  rw [← sum_filter,← sdiff_eq_filter,sum_const,nsmul_eq_mul,hd,cost]
  linarith only [Adjacent.price_star hn hz hz' hu hu' hv hv' ha hb hy hi]

end Bilayer.Triplet.Cluster.Marker
