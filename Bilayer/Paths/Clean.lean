module

public import Bilayer.Paths.Select

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Removing available secondary terms before using the single-end estimate -/

variable {v : ℝ}

theorem clean (hc : Refined z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hS : S ⊆ links i \ insert j M) :
    total (single i j (trimmed M i j C) + reserve z u i S + select z v j i M) ≤
      room z u A (degree (insert j M) i) - S.card*stake z u - 5*stake z v := by
  let D := (M.erase i).erase j
  have he : single i j (trimmed M i j C) =
      prune D (away j (hit i (C + source z u n))) - prune D (away j (hit i (source z u n))) := by
    rw [trimmed,single_jet,map_add,map_add,map_add,add_sub_cancel_right,prune_away,prune_hit]

  let T := links i \ insert j M
  have ha : total (prune D (away j (hit i (C + source z u n))) + select z v j i M) ≤
      A - 5*stake z v := by
    rw [← prune_part hz]
    dsimp only [D]
    rw [← map_add]
    exact (prune_total _ _).trans (hc.2 j i (link_symm hj))
  have hs : reserve z u i T = reserve z u i (T \ S) + reserve z u i S :=
    (sum_sdiff hS).symm
  have ht : total (reserve z u i (T \ S)) ≤ ((T \ S).card:ℝ) * stake z u := by
    refine (total_sum _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun k hk => (deposit_total hz hu (link_ne
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).1)).le
  dsimp only [D] at he
  rw [he,saved_source hn hz u M (link_ne hj),hs,← sub_sub,sub_add_cancel,sub_add_eq_add_sub]
  refine (total_sub _ _).trans ((add_le_add ha ht).trans_eq ?_)
  rw [card_sdiff_of_subset hS,Nat.cast_sub (card_le_card hS)]
  have hcard : (T.card:ℝ) = 4 - degree (insert j M) i := by
    unfold T
    rw [card_sdiff,inter_comm,link_count hn]
    change ((4 - degree (insert j M) i : ℕ) : ℝ) = _
    rw [Nat.cast_sub (degree_le hn (insert j M) i)]
    norm_num
  rw [hcard,room]
  ring

theorem blocked_le (hc : Refined z u v A B C) (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hj : j ∈ links i) (hm : j ∉ M) (hS : S ⊆ links j \ insert i M) :
    total (single j i (trimmed M i j C) + reserve z u j S) ≤
      room z u A (degree (insert i M) j) - S.card*stake z u -
        busyCount (degree M i)*stake z v := by
  have h := clean hc hn hz hu (link_symm hj) hS
  rw [trimmed_swap] at h
  have he := (total_sub _ _).trans (add_le_add h (select_le hn hz hv hj hm))
  rw [add_sub_cancel_right] at he
  exact he.trans_eq (by ring)

end Bilayer.Triplet.Cluster.Paths
