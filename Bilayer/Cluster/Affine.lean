module

public import Bilayer.Cluster.Roots

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Retaining the mean occupied degree on the radial segment -/

def contacts (Y : BellVec n) :=
  ∑ i, ∑ j ∈ links i, total (hit j (hit i Y))

def cost (r : ℕ → ℝ) (Y : BellVec n) :=
  ∑ M : Finset (Rung n), ∑ i ∈ M, r (degree M i) * total (slab M Y)

variable {C Y : BellVec n} {p r : ℕ → ℝ} {K L : ℝ}

theorem cost_const (Y : BellVec n) (K : ℝ) :
    cost (fun _ => K) Y = K * total (number Y) := by
  rw [cost,total_number,mul_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_const,nsmul_eq_mul,(lies_slab M _).total]; ring

theorem cost_degree (Y : BellVec n) :
    cost (fun d => (d:ℝ)) Y = contacts Y := by
  have he (i j : Rung n) (M : Finset (Rung n)) :
      amp (slab M (hit j (hit i Y))) =
      if i ∈ M then (if j ∈ M then total (slab M Y) else 0) else 0 := by
    rw [slab_hit,slab_hit,(lies_slab M _).total]
    split_ifs <;> simp_all
  unfold contacts
  conv_rhs => arg 2; ext i; arg 2; ext j; unfold total
  simp only [he]
  rw [cost]
  conv_rhs =>
    arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun M _ => ?_
  conv_rhs =>
    arg 2; ext i; rw [← ite_sum_zero]
  rw [sum_ite_mem,univ_inter]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show {j ∈ links i | j ∈ M} = links i ∩ M by ext; simp,sum_const,nsmul_eq_mul,degree]

theorem cost_add (Y : BellVec n) (p r : ℕ → ℝ) :
    cost (fun d => p d + r d) Y = cost p Y + cost r Y := by
  simp only [cost,add_mul,sum_add_distrib]

theorem cost_scale (Y : BellVec n) (a : ℝ) (p : ℕ → ℝ) :
    cost (fun d => a * p d) Y = a * cost p Y := by
  simp only [cost,mul_assoc,mul_sum]

theorem cost_mono (hn : 0 < n) (Y : BellVec n)
    (h : ∀ d ≤ 4, p d ≤ r d) : cost p Y ≤ cost r Y := by
  exact sum_le_sum fun M _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h _ (degree_le hn M i)) (total_nonneg _)

theorem cost_linear (hn : 0 < n) (Y : BellVec n)
    (h : ∀ d ≤ 4, p d ≤ K + L * (d:ℝ)) :
    cost p Y ≤ K * total (number Y) + L * contacts Y := by
  rw [← cost_const,← cost_degree,← cost_scale,← cost_add]
  exact cost_mono hn Y h

theorem Control.cost_le (hc : Control z u A B C) (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (Y : BellVec n) :
    total (column z u C Y) ≤ cost (price z u A B) Y := by
  conv_lhs => rw [← sum_slab Y,map_sum]
  exact (total_sum _ _).trans (sum_le_sum fun M _ => hc.fixed hn hz hu ha hb (lies_slab M Y))

theorem Control.column_le (hc : Control z u A B C) (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : ∀ d ≤ 4, price z u A B d ≤ K) (Y : BellVec n) :
    total (column z u C Y) ≤ K * total (number Y) := by
  rw [← cost_const]
  exact (hc.cost_le hn hz hu ha hb Y).trans (cost_mono hn Y hp)

end Bilayer.Triplet.Cluster
