module

public import Bilayer.Paths.Count

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Subtracting the five paths at the centre of the comparison ball -/

variable {v : ℝ}

def select (z v : ℝ) (i j : Rung n) (M : Finset (Rung n)) :=
  reserve z v j (first i j \ M) + reserve z v j (second i j \ M)

def part (z v : ℝ) (i j : Rung n) :=
  reserve z v j (first i j) + reserve z v j (second i j)

def Refined (z u v A B : ℝ) (C : BellVec n) : Prop :=
  Control z u A B C ∧ ∀ i, ∀ j ∈ links i,
    total (away i (hit j (C + source z u n)) + part z v i j) ≤ A - 5*stake z v

theorem reserve_le (hz : 0 < z) (hv : 0 ≤ v) (hj : j ∉ S) :
    total (reserve z v j S) ≤ S.card * stake z v := by
  refine (total_sum _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hk => (deposit_total hz hv (ne_of_mem_of_not_mem hk hj).symm).le

theorem prune_reserve (hz : 0 < z) (v : ℝ) (hi : i ∉ S) (hj : j ∉ S) (M : Finset (Rung n)) :
    prune ((M.erase j).erase i) (reserve z v j S) = reserve z v j (S \ M) := by
  rw [reserve,map_sum,reserve,sdiff_eq_filter,sum_filter]
  refine sum_congr rfl fun k hk => ?_
  have hjk := (ne_of_mem_of_not_mem hk hj).symm
  by_cases hm : k ∈ M
  · rw [prune_vanish (k:=k) (by simp [hm,ne_of_mem_of_not_mem hk hi,hjk.symm])
      (show Filled k (deposit z v j k) by
        rw [Filled,deposit,map_smul,(seed_bounds hz hjk).2.1])]
    simp [hm]
  rw [prune_deposit hz hjk (by simp) (by simp [hm]),ite_eq_left hm]

theorem prune_part (hz : 0 < z) (v : ℝ) (i j : Rung n) (M : Finset (Rung n)) :
    prune ((M.erase j).erase i) (part z v i j) = select z v i j M := by
  have hi : i ∉ first i j := fun h => link_ne (primary_subset i j h) rfl
  have hi' : i ∉ second i j := fun h => link_ne (other_subset i j h) rfl
  rw [part,select,map_add,prune_reserve hz v hi (by simp [first]),
    prune_reserve hz v hi' (by simp [second,first])]

theorem select_le (hn : 0 < n) (hz : 0 < z) (hv : 0 ≤ v)
    (hj : j ∈ links i) (hm : j ∉ M) :
    total (select z v i j M) ≤ (5-busyCount (degree M i))*stake z v := by
  obtain ⟨h₁,h₂⟩ := counts hn hj
  have h₃ : ((first i j).card:ℝ) = 3 := by exact_mod_cast h₁
  have h₄ : ((second i j).card:ℝ) = 2 := by exact_mod_cast h₂
  have hh (T : Finset (Rung n)) :
      ((T \ M).card:ℝ) + (T ∩ M).card = T.card := by
    rw [← Nat.cast_add,card_sdiff_add_card_inter]
  rw [select]
  refine (total_add _ _).trans ((add_le_add (reserve_le hz hv (by simp [first]))
    (reserve_le hz hv (by simp [second,first]))).trans ?_)
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (stake_nonneg hz hv)
  linarith only [hh (first i j),hh (second i j),busy_count hm i,h₃,h₄]

end Bilayer.Triplet.Cluster.Paths
