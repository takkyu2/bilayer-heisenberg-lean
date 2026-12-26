module

public import Bilayer.Adjacent.Trim
public import Bilayer.Paths.Packet

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # The single-end allowance with prescribed paths removed -/

theorem clean_joint (hc : Compatible z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hd : 2 ≤ degree (insert j M) i) (hS : S ⊆ links i \ insert j M) :
    total (single i j (trimmed M i j C) + reserve z u i S + select z v j i M) +
      total (joint i j (trimmed M i j C) + deposit z u i j) ≤
      room z u A (degree (insert j M) i) - S.card*stake z u - 5*stake z v := by
  let D := (M.erase i).erase j
  have he : single i j (trimmed M i j C) =
      prune D (away j (hit i (C + source z u n))) - prune D (away j (hit i (source z u n))) := by
    rw [trimmed,single_jet,map_add,map_add,map_add,add_sub_cancel_right,prune_away,prune_hit]

  let T := links i \ insert j M
  obtain ⟨k,hk,hm⟩ := third_site hd hj
  have ha := (prune_skip hm _).trans (hc.2 i j hj k hk)
  have he' := split_joint (C:=C) (M:=M) (u:=u) hn hz hj (part_clear hz v (link_symm hj))
  dsimp only at he'
  rw [he',prune_part hz] at ha
  have hs : reserve z u i T = reserve z u i (T \ S) + reserve z u i S :=
    (sum_sdiff hS).symm
  have ht : total (reserve z u i (T \ S)) ≤ ((T \ S).card:ℝ) * stake z u := by
    refine (total_sum _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun k hk => (deposit_total hz hu (link_ne
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).1)).le
  dsimp only [D] at he
  rw [he,saved_source hn hz u M (link_ne hj),hs,← sub_sub,sub_add_cancel,sub_add_eq_add_sub]
  refine (add_le_add (total_sub _ _) le_rfl).trans ?_
  rw [add_right_comm _ (total (reserve z u i (T \ S)))]
  refine (add_le_add ha ht).trans_eq ?_
  rw [card_sdiff_of_subset hS,Nat.cast_sub (card_le_card hS)]
  have hcard : (T.card:ℝ) = 4 - degree (insert j M) i := by
    unfold T
    rw [card_sdiff,inter_comm,link_count hn]
    change ((4 - degree (insert j M) i : ℕ) : ℝ) = _
    rw [Nat.cast_sub (degree_le hn (insert j M) i)]
    norm_num
  rw [hcard,room]
  ring

end Bilayer.Triplet.Cluster.Adjacent
