module

public import Bilayer.Counted.Pair

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Counted
open Function Translation

open Spin Paths

variable {n : ℕ} {M : Finset (Rung n)} {i : Rung n}
variable {Y C : BellVec n} {z u v A B G K g : ℝ}

variable {j : Rung n}

/-! # A separate price for isolated rungs and pairs -/

def smallPrice (z u A B : ℝ) (d : ℕ) :=
  (4-(d:ℝ))*freePrice z u A B d + d*pairRate z u A B

def token (z u A B : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (i j : Rung n) :=
  if i ∈ M then
    if j ∈ M then pairRate z u A B * total Y
    else freePrice z u A B (degree M i) * total Y
  else 0

theorem edge (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hy : Lies M Y) (hm : M.card ≤ 2) :
    total (stripVac (bill z u i j (jet i j C) Y)) ≤
      token z u A B M Y i j + token z u A B M Y j i := by
  by_cases h : i ∈ M ∧ j ∈ M
  · have he : bill z u i j (jet i j C) Y = bill z u i j (trimmed M i j C) Y :=
      bill_prune hz (link_ne hj) (by simp) (by simp)
        (fun _ hk => hy.filled (mem_erase.mp (mem_erase.mp hk).2).2) _ _
    rw [he]
    refine (pair_charge hc hn hz hu hj h.1 h.2 hy hm).trans_eq ?_
    simp only [token,ite_eq_left h.1,ite_eq_left h.2]
    ring
  refine (total_strip _).trans ((hc.edge hn hz hu hj hy).trans_eq ?_)
  by_cases hi : i ∈ M
  · have hj' : j ∉ M := fun hj₀ => h ⟨hi,hj₀⟩
    simp [token,Cluster.fee,hi,hj']
  simp [token,Cluster.fee,hi]

theorem token_sum (hn : 0 < n) (hi : i ∈ M) (Y : BellVec n) :
    ∑ j ∈ links i, token z u A B M Y i j = smallPrice z u A B (degree M i) * total Y := by
  have he : (links i \ M).card = 4 - degree M i := by
    rw [card_sdiff,link_count hn,inter_comm,degree]
  have hd : ((links i \ M).card : ℝ) = 4 - degree M i := by
    rw [he,Nat.cast_sub (degree_le hn M i)]
    norm_num
  simp only [token,ite_eq_left hi]
  rw [sum_ite,show {x ∈ links i | x ∈ M} = links i ∩ M by ext; simp,← sdiff_eq_filter,
    sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    show #(links i ∩ M) = degree M i from rfl,hd,smallPrice]
  ring

theorem small_column (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hy : Lies M Y) (hm : M.card ≤ 2) :
    total (stripVac (column z u C Y)) ≤ ∑ i ∈ M, smallPrice z u A B (degree M i) * total Y := by
  simp only [column,LinearMap.sum_apply,map_sum]
  refine (total_sum _ _).trans ?_
  refine le_trans (b := ∑ i, ∑ a : Bool, (token z u A B M Y i (i+lattice n a) +
    token z u A B M Y (i+lattice n a) i)) ?_ ?_
  · exact sum_le_sum fun i _ => (total_sum _ _).trans
      (sum_le_sum fun a _ => edge hc hn hz hu (link_add i a) hy hm)
  rw [roots hn (token z u A B M Y),← sum_subset (subset_univ M) (fun i _ hi =>
    by simp [token,hi])]
  exact (sum_congr rfl fun _ hi => token_sum hn hi Y).le

end Bilayer.Triplet.Cluster.Counted
