module

public import Bilayer.Adjacent.Paid

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # The same bound with the shifted single and the original single -/

theorem funded (hc : Compatible z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hj : j ∈ links i) (hj' : j ∈ M)
    (hS : S ⊆ links i \ insert j M) :
    let x := trimmed M i j C
    let a := singleCap z u A (total (joint i j x + deposit z u i j)) (degree M i)
    total (single i j x) ≤ a ∧
    total (single i j x + (reserve z u i S + select z v j i M)) ≤
      a - S.card*stake z u - 5*stake z v := by
  dsimp only [singleCap]
  rw [← add_assoc]
  by_cases hd : 2 ≤ degree M i
  · rw [ite_eq_left hd]
    have h : 2 ≤ degree (insert j M) i := by rwa [insert_eq_of_mem hj']
    have hs := single_joint hc.1.1 hn hz hu hj h
    have hl := clean_joint hc hn hz hu hj h hS
    rw [insert_eq_of_mem hj'] at hs hl
    exact ⟨by linarith only [hs],by linarith only [hl]⟩
  rw [ite_eq_right hd,sub_zero]
  have hs := hc.1.1.trimmed_single hn hz hu M hj
  have hl := clean hc.1 hn hz hu hj hS
  rw [insert_eq_of_mem hj'] at hs hl
  exact ⟨hs,hl⟩

theorem trace_le (hj : j ∈ links i) (hy : Lies M Y) :
    total (tracePair i j Y) ≤ Real.sqrt 3 * total Y := by
  rw [(lies_trace hy i j).total,hy.total]
  exact amp_trace (link_ne hj) Y

end Bilayer.Triplet.Cluster.Adjacent
