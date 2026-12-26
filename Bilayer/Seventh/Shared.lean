module

public import Bilayer.Seventh.Nine

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths Counted Diagram

variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}

def shared (G K : ℝ) (d : ℕ) := G - (G-K)/(if d = 4 then 9 else 4)

theorem shared_sum (hn : 0 < n) (hm : 4 ≤ M.card)
    {G K x : ℝ} (hK : K ≤ G) (c : ℕ → ℝ) (hc : ∀ d ≤ 4, c d ≤ shared G K d + x) :
    (∑ j ∈ M, c (degree M j)) + (G-K) ≤ (G+x) * M.card := by
  have hz := sub_nonneg.mpr hK
  by_cases h : ∃ i ∈ M, degree M i = 4
  · obtain ⟨i,hi,hd⟩ := h
    have ht : (9:ℝ) ≤ M.card + ((fringe M).card:ℝ) := by exact_mod_cast nine hn hi hd
    have he : ∑ j ∈ M, c (degree M j) ≤ ∑ j ∈ M,
        ((G+x) - (1+(if degree M j ≠ 4 then (1:ℝ) else 0))*((G-K)/9)) := by
      refine sum_le_sum fun j _ => (hc _ (degree_le hn _ j)).trans ?_
      unfold shared
      by_cases hj : degree M j = 4 <;> simp [hj] <;> linarith
    rw [sum_sub_distrib,← sum_mul,sum_const,sum_add_distrib,sum_const,sum_boole,
        nsmul_eq_mul,nsmul_eq_mul,mul_one] at he
    unfold fringe at ht
    linarith only [he,mul_le_mul_of_nonneg_right ht hz]
  push Not at h
  have he : ∑ j ∈ M, c (degree M j) ≤ ∑ _j ∈ M, ((G+x) - (G-K)/4) := by
    refine sum_le_sum fun j hj => (hc _ (degree_le hn _ j)).trans ?_
    simp only [shared,h j hj,ite_false]
    linarith
  rw [sum_const,nsmul_eq_mul] at he
  have ht : (4:ℝ) ≤ M.card := by exact_mod_cast hm
  linarith only [he,mul_le_mul_of_nonneg_right ht hz]

end Bilayer.Triplet.Cluster.Marker
