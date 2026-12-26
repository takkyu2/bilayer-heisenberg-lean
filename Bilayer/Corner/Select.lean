module

public import Bilayer.Corner.Reserve

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # The cost after removing selected neighbours -/

theorem saved_source (hn : 0 < n) (hz : 0 < z) (u : ℝ)
    (M : Finset (Rung n)) (hij : i ≠ j) :
    prune ((M.erase i).erase j) (away j (hit i (source z u n))) =
      reserve z u i (links i \ insert j M) := by
  let D := (M.erase i).erase j
  have he (k : Rung n) (hk : k ∈ links i) :
      prune D (away j (deposit z u i k)) =
        if k ∈ insert j M then 0 else deposit z u i k := by
    by_cases hj : k = j
    · subst k
      rw [away_eq,deposit,map_smul,(seed_bounds hz (link_ne hk)).2.1,sub_self,map_zero]
      simp
    have h₁ : Filled k (deposit z u i k) := by
      rw [Filled,deposit,map_smul,(seed_bounds hz (link_ne hk)).2.1]
    have hji := hij.symm
    rw [away_eq,deposit,map_smul,hit_seed hz (link_ne hk),ite_eq_right (not_or.mpr ⟨hji,Ne.symm hj⟩),
      smul_zero,sub_zero,← deposit]
    by_cases hm : k ∈ M
    · rw [prune_vanish (show k ∈ D by simp [D,hj,hm,(link_ne hk).symm]) h₁,ite_eq_left (by simp [hm])]
    rw [prune_deposit hz (link_ne hk) (by simp [D]) (by simp [D,hm]),ite_eq_right (by simp [hj,hm])]
  rw [source_links hn hz,map_sum,map_sum]
  unfold reserve
  rw [sdiff_eq_filter,sum_filter]
  refine sum_congr rfl fun k hk => ?_
  rw [he k hk]
  by_cases h : k ∈ insert j M <;> simp [h]

theorem trimmed_reserve (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hS : S ⊆ links i \ insert j M) :
    total (single i j (trimmed M i j C) + reserve z u i S) ≤
      room z u A (degree (insert j M) i) - S.card*stake z u := by
  let D := (M.erase i).erase j
  have he : single i j (trimmed M i j C) =
      prune D (away j (hit i (C + source z u n))) - prune D (away j (hit i (source z u n))) := by
    rw [trimmed,single_jet,map_add,map_add,map_add,add_sub_cancel_right,prune_away,prune_hit]

  let T := links i \ insert j M
  have ha : total (prune D (away j (hit i (C + source z u n)))) ≤ A :=
    (prune_total D _).trans (hc.2 i j hj).1
  have hs : reserve z u i T = reserve z u i (T \ S) + reserve z u i S :=
    (sum_sdiff hS).symm
  have ht : total (reserve z u i (T \ S)) ≤ ((T \ S).card:ℝ) * stake z u := by
    refine (total_sum _ _).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun k hk => (deposit_total hz hu (link_ne
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hk).1).1)).le
  dsimp only [D] at he
  rw [he,saved_source hn hz u M (link_ne hj),hs,← sub_sub,sub_add_cancel]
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

end Bilayer.Triplet.Cluster.Corner
