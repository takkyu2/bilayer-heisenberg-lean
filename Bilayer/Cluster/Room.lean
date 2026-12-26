module

public import Bilayer.Cluster.Prune
public import Bilayer.Cluster.Column

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Number of available sites on a star -/

def degree (M : Finset (Rung n)) (i : Rung n) := (links i ∩ M).card
def room (z u A : ℝ) (d : ℕ) := (4-d:ℝ)*stake z u + A

def Control (z u A B : ℝ) (C : BellVec n) : Prop :=
  Isotropic C ∧ ∀ i, ∀ j ∈ links i,
    total (away j (hit i (C + source z u n))) ≤ A ∧
    total (hit j (hit i (C + source z u n))) ≤ B

def trimmed (M : Finset (Rung n)) (i j : Rung n) (C : BellVec n) :=
  jet i j (prune ((M.erase i).erase j) C)

theorem trimmed_vac (M : Finset (Rung n)) (i j : Rung n) (C : BellVec n) :
    trimmed M i j C 0 = 1 := jet_vac _ _ _

theorem trimmed_swap (M : Finset (Rung n)) (i j : Rung n) (C : BellVec n) :
    trimmed M i j C = trimmed M j i C := by
  rw [trimmed,trimmed,jet_swap,erase_right_comm]

theorem link_symm (hj : j ∈ links i) : i ∈ links j := by
  obtain ⟨⟨a,_|_⟩,_,rfl⟩ := mem_image.mp hj
  · change i ∈ links (i-lattice n a)
    have he := link_add (i-lattice n a) a
    rwa [sub_add_cancel] at he
  exact link_sub _ _

theorem degree_le (hn : 0 < n) (M : Finset (Rung n)) (i : Rung n) :
    degree M i ≤ 4 :=
  (card_le_card (show links i ∩ M ⊆ links i from inter_subset_left)).trans_eq (link_count hn i)

theorem degree_insert (hj : j ∈ links i) (hm : j ∉ M) :
    degree (insert j M) i = degree M i + 1 := by
  have he : links i ∩ insert j M = insert j (links i ∩ M) := by
    ext k
    by_cases hk : k = j <;> simp [hk,hj]
  rw [degree,degree,he,card_insert_of_notMem (by simp [hm])]

theorem stake_nonneg (hz : 0 < z) (hu : 0 ≤ u) : 0 ≤ stake z u :=
  have := q_pos hz
  by unfold stake; positivity

theorem trimmed_source (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (M : Finset (Rung n)) (hij : i ≠ j) :
    total (prune ((M.erase i).erase j) (away j (hit i (source z u n)))) ≤
      (4-degree (insert j M) i:ℝ)*stake z u := by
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
  refine (total_sum _ _).trans ?_
  change ∑ k ∈ links i, total (prune D _) ≤ _
  calc
    _ = ∑ k ∈ links i, if k ∉ insert j M then stake z u else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [he k hk]
      by_cases h : k ∈ insert j M <;> simp [h,deposit_total hz hu (link_ne hk)]
    _ ≤ (4-degree (insert j M) i:ℝ)*stake z u := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,← sdiff_eq_filter,card_sdiff,inter_comm,link_count hn]
      change ((4 - degree (insert j M) i : ℕ) : ℝ) * _ ≤ _
      rw [Nat.cast_sub (degree_le hn (insert j M) i)]; norm_num

variable {C : BellVec n}

theorem Control.trimmed_single (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (M : Finset (Rung n)) (hj : j ∈ links i) :
    total (single i j (trimmed M i j C)) ≤ room z u A (degree (insert j M) i) := by
  let D := (M.erase i).erase j
  have he : single i j (trimmed M i j C) =
      prune D (away j (hit i (C + source z u n))) - prune D (away j (hit i (source z u n))) := by
    rw [trimmed,single_jet,map_add,map_add,map_add,add_sub_cancel_right,prune_away,prune_hit]
  rw [he,room,add_comm _ A]
  exact (total_sub _ _).trans (add_le_add ((prune_total D _).trans (hc.2 i j hj).1)
    (trimmed_source hn hz hu M (link_ne hj)))

theorem Control.trimmed_general (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (M : Finset (Rung n)) (hj : j ∈ links i) :
    total (single i j (trimmed M i j C)) ≤ 3*stake z u + A := by
  have h₁ : 1 ≤ (degree (insert j M) i : ℝ) := by
    have h₂ : 0 < degree (insert j M) i :=
      card_pos.mpr ⟨j,mem_inter.mpr ⟨hj,mem_insert_self _ _⟩⟩
    exact_mod_cast Nat.succ_le_of_lt h₂
  exact (hc.trimmed_single hn hz hu M hj).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith) (stake_nonneg hz hu)) le_rfl)

theorem Control.trimmed_joint (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (M : Finset (Rung n)) (hj : j ∈ links i) :
    total (joint i j (trimmed M i j C) + deposit z u i j) ≤ B := by
  have he := (prune_total ((M.erase i).erase j) _).trans (hc.2 i j hj).2
  rw [map_add,map_add,link_deposit hn hz u hj,map_add,prune_deposit hz (link_ne hj)
    (by simp) (by simp) u,prune_hit,prune_hit] at he
  rw [trimmed,joint_jet]; exact he

theorem Control.trimmed_iso (hc : Control z u A B C) (M : Finset (Rung n)) (i j : Rung n) :
    Isotropic (single i j (trimmed M i j C)) := by
  rw [trimmed,single_jet]
  exact (hc.1.prune' _).single' _ _

end Bilayer.Triplet.Cluster
