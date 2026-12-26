module

public import Bilayer.Interior.Side.Move

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Corner Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

theorem faces (hn : 0 < n) (hu : 0 ≤ u) (hy : Lies M Y) :
    available u (degree M i) * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) ≤
      (∑ j ∈ links i ∩ M, ∑ _ ∈ Corner.inside M i j,
        8*extra u * total (tracePair i j Y)) + correction u (degree M i) * total Y := by
  rw [available,mul_sum,correction]
  have hv : 0 ≤ 8 * extra u := by unfold extra; positivity
  split
  next h =>
    have hg : (links i \ M).Nonempty := by
      rw [← card_pos,card_sdiff,link_count hn,inter_comm,← degree,h]
      decide
    obtain ⟨f,hf⟩ := hg
    have hs := Finset.sum_le_sum (s:=links i ∩ M) (f:=fun j =>
        1 * (8*extra u) * total (tracePair i j Y))
      (g:=fun j => (∑ _ ∈ Corner.inside M i j, 8*extra u * total (tracePair i j Y)) +
        (if j = i - f + i then u/4 * total Y else 0)) (by
      intro j hj
      have ht := total_nonneg (tracePair i j Y)
      split
      · refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => mul_nonneg hv ht) ?_
        have h' := mul_le_mul_of_nonneg_left (trace_budget (link_ne (mem_inter.mp hj).1) hy) hu
        unfold extra
        linarith only [h']
      next hne =>
        have h₁ : (Corner.inside M i j).Nonempty := by
          refine ⟨Corner.diag i j f,mem_erase.mpr ⟨?_,mem_image.mpr ⟨f,hf,rfl⟩⟩⟩
          intro he
          apply hne
          calc
            j = Corner.diag i j f - f + i := by unfold Corner.diag; abel
            _ = _ := by rw [he]
        rw [add_zero,one_mul,sum_const,nsmul_eq_mul]
        exact le_mul_of_one_le_left (mul_nonneg hv ht) (by exact_mod_cast card_pos.mpr h₁))
    rw [sum_add_distrib,sum_ite_eq'] at hs
    refine hs.trans (add_le_add le_rfl ?_)
    split
    · exact le_rfl
    exact mul_nonneg (by positivity) (total_nonneg _)
  next h =>
    rw [zero_mul,add_zero]
    refine sum_le_sum fun j _ => ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc _ (8 * extra u)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (max_le (targets_size hn M i j) (Nat.cast_nonneg _)) hv)
      (total_nonneg (tracePair i j Y))

theorem neighbours (hu : 0 ≤ u) (Y : BellVec n) (hi : i ∈ M) (hj : j ∈ links i ∩ M) :
    (∑ k ∈ Corner.inside M i j, if k ∈ M then extra u * total (tracePair i j Y) else 0) ≤
      received u (degree M j) * total (tracePair i j Y) := by
  have hq := Corner.blocked M (link_symm (mem_inter.mp hj).1)
    (sdiff_subset (s:=links i) (t:=M))
  rw [← sum_filter,show (Corner.inside M i j).filter (· ∈ M) = Corner.inside M i j ∩ M by
    ext; simp,sum_const,nsmul_eq_mul,← mul_assoc,received]
  apply mul_le_mul_of_nonneg_right _ (total_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by unfold extra; positivity)
  unfold Corner.inside
  rw [insert_eq_of_mem hi] at hq
  linarith

end Bilayer.Triplet.Cluster.Interior.Side
