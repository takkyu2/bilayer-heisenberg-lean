module

public import Bilayer.Adjacent.Cross

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # A joint and a single share one budget after pruning -/

theorem split_joint (hn : 0 < n) (hz : 0 < z) (hj : j ∈ links i)
    {p : BellVec n} (hp : away j p = p) :
    let T := hit i (C + source z u n)
    let D := (M.erase i).erase j
    total (prune D (T + p)) =
      total (prune D (away j T) + prune D p) +
        total (joint i j (trimmed M i j C) + deposit z u i j) := by
  dsimp only
  have he : hit j p = 0 := by rw [away_eq] at hp; exact sub_eq_self.mp hp
  rw [total_split j,← prune_away,← prune_hit,map_add (away j),hp,map_add (hit j),he,add_zero,
    map_add (hit i),map_add (hit j),link_deposit hn hz u hj,map_add (prune _),
    map_add (prune _),prune_deposit hz (link_ne hj) (by simp) (by simp) u,
    prune_hit,prune_hit,trimmed,joint_jet]

theorem single_joint (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i)
    (hd : 2 ≤ degree (insert j M) i) :
    total (single i j (trimmed M i j C)) +
      total (joint i j (trimmed M i j C) + deposit z u i j) ≤
        room z u A (degree (insert j M) i) := by
  let D := (M.erase i).erase j
  obtain ⟨k,hk,hm⟩ := third_site hd hj
  have ha := (prune_skip hm (hit i (C + source z u n))).trans (hc.2 i k hk).1
  have he := split_joint (C:=C) (M:=M) (u:=u) hn hz hj (p:=0) (map_zero _)
  simp only [map_zero,add_zero] at he
  rw [he] at ha
  have h : single i j (trimmed M i j C) =
      prune D (away j (hit i (C + source z u n))) - prune D (away j (hit i (source z u n))) := by
    rw [trimmed,single_jet,map_add,map_add,map_add,add_sub_cancel_right,prune_away,prune_hit]
  rw [h,room]
  refine (add_le_add (total_sub _ _) le_rfl).trans ?_
  dsimp only [D]
  linarith only [ha,trimmed_source hn hz hu M (link_ne hj)]

end Bilayer.Triplet.Cluster.Adjacent
