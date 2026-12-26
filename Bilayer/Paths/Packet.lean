module

public import Bilayer.Paths.Walks

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Cost of the unpaired part including the change of radius -/

variable {v : ℝ} {D : Finset (Rung n × Rung n)}

def packet (z v : ℝ) (j : Rung n) (D : Finset (Rung n × Rung n)) :=
  ∑ x ∈ D, deposit z v j x.2

theorem picked_eq (z v : ℝ) (i j : Rung n) :
    packet z v j (picked i j) = part z v i j := by
  rw [packet,picked,sum_union (forks_disjoint i j),branch,forks,
    sum_image (fun _ _ _ _ he => congrArg Prod.snd he),
    sum_image (fun _ _ _ _ he => congrArg Prod.snd he)]
  simp only [part,reserve]

theorem packet_le (hz : 0 < z) (hv : 0 ≤ v) (h : D ⊆ walks j) :
    total (packet z v j D) ≤ D.card * stake z v := by
  refine (total_sum _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp (h hx)
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  exact (deposit_total hz hv (mem_erase.mp hk).1.symm).le

theorem packet_sub (z v u : ℝ) (j : Rung n) (D : Finset (Rung n × Rung n)) :
    packet z v j D - packet z u j D = packet z (v-u) j D := by
  rw [packet,packet,packet,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [deposit,deposit,deposit,← sub_smul,sub_div,Complex.ofReal_sub]

theorem part_clear (hz : 0 < z) (v : ℝ) (hj : j ∈ links i) :
    away i (part z v i j) = part z v i j := by
  have hi : i ∉ first i j := fun h => link_ne (primary_subset i j h) rfl
  have hi' : i ∉ second i j := fun h => link_ne (other_subset i j h) rfl
  rw [away_eq,part,map_add,
    show hit i (reserve z v j (first i j)) = 0 from
      (reserve_features hz v (link_ne hj) hi (by simp [first])).2,
    show hit i (reserve z v j (second i j)) = 0 from
      (reserve_features hz v (link_ne hj) hi' (by simp [second,first])).2,add_zero,sub_zero]

theorem remainder_le (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hv : u ≤ v) (hj : j ∈ links i) :
    total (away i (-packet z u j (walks j)) + part z v i j) ≤ 7 * stake z v := by
  have he : -packet z u j (walks j) + part z v i j =
      packet z (v-u) j (picked i j) - packet z u j (walks j \ picked i j) := by
    rw [← picked_eq,← packet_sub,packet,packet,packet,packet,sum_sdiff_eq_sub (chosen hj)]
    abel
  have hl : (walks j \ picked i j).card = 7 := by
    rw [card_sdiff_of_subset (chosen hj),walks_card hn,picked_card hn hj]
  have h := total_away i (-packet z u j (walks j) + part z v i j)
  rw [map_add,part_clear hz v hj,he] at h
  refine h.trans ((total_sub _ _).trans ((add_le_add
    (packet_le hz (sub_nonneg.mpr hv) (chosen hj))
    (packet_le hz hu sdiff_subset)).trans ?_))
  rw [picked_card hn hj,hl]
  push_cast
  have ht := stake_nonneg hz (sub_nonneg.mpr hv)
  unfold stake at *
  linarith only [ht]

end Bilayer.Triplet.Cluster.Paths
