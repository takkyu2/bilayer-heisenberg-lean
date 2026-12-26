module

public import Bilayer.Counted.Excitation
public import Bilayer.Paths.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Counted
open Function Translation

open Spin Paths


variable {n : ℕ} {M : Finset (Rung n)} {i : Rung n}
variable {Y C : BellVec n} {z u v A B G K g : ℝ}

/-! # Each support pays the gap once, shared between the occupied rungs -/

def charge (G K : ℝ) (m d : ℕ) := G - (G-K)/(max m (d+1):ℕ)

theorem degree_lt (hi : i ∈ M) : degree M i < M.card := by
  apply card_lt_card
  refine ⟨inter_subset_right,fun h => ?_⟩
  exact link_ne (mem_inter.mp (h hi)).1 rfl

theorem charge_le (h : K ≤ G) (hi : i ∈ M) {m : ℕ} (hm : m ≤ M.card) :
    charge G K m (degree M i) ≤ G - (G-K)/(M.card:ℝ) := by
  have hc : 0 < (max m (degree M i+1):ℕ) :=
    lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  unfold charge
  exact sub_le_sub_left (div_le_div_of_nonneg_left (sub_nonneg.mpr h)
    (by exact_mod_cast hc) (by exact_mod_cast max_le hm (degree_lt hi))) _

theorem one_fixed (hc : Refined z u v A B C) (hn : 0 < n)
    (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hK : K ≤ G) {m : ℕ} (hp : ∀ d ≤ 4, Paths.reduced z u v A B d ≤
      charge G K m d + 4*credit (raised u))
    (hne : M.Nonempty) (hm : m ≤ M.card) (hy : Lies M Y) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G+4*credit (raised u)) * (M.card:ℝ) * total Y := by
  have hN : 0 < (M.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hh := (total_strip _).trans (fixed_estimate hc hn hz hz' hq hu hu' hv hv' ha hb hy)
  have hcost : total (stripVac (column z (raised u) C Y)) ≤
      ∑ _i ∈ M, (G - (G-K)/(M.card:ℝ) + 4*credit (raised u))*total Y := by
    refine hh.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (total_nonneg Y))
    exact (hp _ (degree_le hn _ _)).trans (add_le_add_left (charge_le hK hi hm) _)
  rw [sum_const,nsmul_eq_mul] at hcost
  apply (add_le_add_left hcost _).trans
  exact le_of_eq (by field_simp; ring)

theorem project_sum {W : Op (Rung n)} {D L : ℝ} (hy : Y 0 = 0)
    (h : ∀ (M : Finset (Rung n)), M.Nonempty → ∀ y, Lies M y →
      total (stripVac (W y)) + D*total y ≤ L*(M.card:ℝ)*total y) :
    total (stripVac (W Y)) + D*total Y ≤ L*total (number Y) := by
  conv_lhs => lhs; rw [← sum_slab Y,map_sum,map_sum]
  refine (add_le_add_left (total_sum _ _) _).trans ?_
  rw [total_number,show total Y = ∑ M, amp (slab M Y) from rfl,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun M _ => ?_
  by_cases hm : M = ∅
  · subst M
    have he : slab ∅ Y = 0 := by ext k; by_cases hk : k = 0 <;> simp [slab_apply,hk,hy]
    simp [he]
  have hf := h M (nonempty_iff_ne_empty.mpr hm) _ (lies_slab M Y)
  rw [(lies_slab M Y).total,mul_assoc L] at hf
  exact hf

end Bilayer.Triplet.Cluster.Counted
