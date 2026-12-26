module

public import Bilayer.Corner.Directed
public import Bilayer.Corner.Routes

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # Refund at each root, including blocked destinations -/

def unitCost (u : ℝ) : ℝ := Real.sqrt 3 * (7*u/96)
def rebate (u : ℝ) (d : ℕ) : ℝ := max (3-(d:ℝ)) 0 * unitCost u

theorem one_destination (hz : 0 < z) (hu : 0 ≤ u)
    (hy : Lies M Y) (hi : i ∈ M) (hj : j ∈ links i ∩ M) (hk : k ∈ inside M i j) :
    total (routeI z u i M Y j k + routeO z u i M Y (i-j+k) k) +
        unitCost u * total (tracePair i j Y) ≤
      payI u i M Y j k + payO u M Y (i-j+k) k := by
  have hij := link_ne (mem_inter.mp hj).1
  obtain ⟨hf,hfk,_⟩ := side_info (mem_inter.mp hj).1 hk
  unfold routeI routeO payI payO unitCost
  by_cases h : k ∈ M
  · simp only [h,not_true_eq_false,ite_false,add_zero,zero_add,total_zero]
    have h' := mul_le_mul_of_nonneg_left (trace_budget hij hy) hu
    linarith only [h']
  simp only [ite_eq_left h]
  have hh := across hz hu hy hi (mem_inter.mp hj).2 hf h hij hfk
  have hn := total_nonneg (tracePair i j Y)
  have he : 0 ≤ Real.sqrt 3 * u * total (tracePair i j Y) := by positivity
  linarith only [hh,he]

theorem root_move (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hy : Lies M Y) (hi : i ∈ M) :
    total (∑ j ∈ links i, move z u M Y i j) +
      rebate u (degree M i) * (∑ j ∈ links i ∩ M, total (tracePair i j Y)) ≤
    ∑ j ∈ links i, fee u M Y i j := by
  rw [sum_move z u _ hi,sum_fee u _ hi,mul_sum]
  refine (add_le_add_left (total_sum _ _) _).trans ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  have hcard : max (3-(degree M i:ℝ)) 0 ≤ ((inside M i j).card:ℝ) :=
    max_le (targets_size hn M i j) (Nat.cast_nonneg _)
  have ht : rebate u (degree M i) * total (tracePair i j Y) ≤
      ∑ _ ∈ inside M i j, unitCost u * total (tracePair i j Y) := by
    rw [sum_const,nsmul_eq_mul,← mul_assoc,rebate]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard
      (by unfold unitCost; positivity)) (total_nonneg _)
  refine (add_le_add (total_sum _ _) ht).trans ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ hk => one_destination hz hu hy hi hj hk

end Bilayer.Triplet.Cluster.Corner
