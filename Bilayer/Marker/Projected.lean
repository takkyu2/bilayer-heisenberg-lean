module

public import Bilayer.Marker.Fixed
public import Bilayer.Counted.Projected

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths


variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

open Counted
variable {G K : ℝ}

theorem large_support (hc : Grant z u v A B f C) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hK : K ≤ G) {m : ℕ} (hp : ∀ d ≤ 4, cost z u v A B f d ≤
      Counted.charge G K m d + 4*credit (raised u))
    (hne : M.Nonempty) (hm : m ≤ M.card) (hy : Lies M Y) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G+4*credit (raised u)) * (M.card:ℝ) * total Y := by
  have hN : 0 < (M.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have hh := (total_strip _).trans (fixed hc hn hz hz' hq hu hu' hv hv' ha hb hy)
  have hcost : total (stripVac (column z (raised u) C Y)) ≤
      ∑ _i ∈ M, (G - (G-K)/(M.card:ℝ) + 4*credit (raised u))*total Y := by
    refine hh.trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (total_nonneg Y))
    exact (hp _ (degree_le hn _ _)).trans (add_le_add_left (Counted.charge_le hK hi hm) _)
  rw [sum_const,nsmul_eq_mul] at hcost
  apply (add_le_add_left hcost _).trans
  exact le_of_eq (by field_simp; ring)

theorem projected_bound (hc : Grant z u v A B f C) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hK : K ≤ G)
    (hs : ∀ d ≤ 1, smallPrice z u A B d ≤ K + 4*credit u)
    (hp : ∀ d ≤ 4, cost z u v A B f d ≤ Counted.charge G K 3 d + 4*credit (raised u))
    (hy : Y 0 = 0) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G + 4*credit (raised u)) * total (number Y) := by
  refine project_sum hy ?_
  intro M hM y h
  rcases le_or_gt M.card 2 with hm|hm
  · exact two_fixed hc.1.1.1 hn hz hu hK hs hM hm h
  exact large_support hc hn hz hz' hq hu hu' hv hv' ha hb hK hp hM hm h

end Bilayer.Triplet.Cluster.Marker
