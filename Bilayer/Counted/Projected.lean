module

public import Bilayer.Counted.Small

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Counted
open Function Translation

open Spin Paths

variable {n : ℕ} {M : Finset (Rung n)} {i : Rung n}
variable {Y C : BellVec n} {z u v A B G K g : ℝ}

variable {j : Rung n}

/-! # Combine the two projected estimates before summing over supports -/

theorem raise_column (z u : ℝ) (C Y : BellVec n) :
    column z (raised u) C Y = column z u C Y - (Spin.shift:ℂ) • ((4:ℂ) • number Y) := by
  simp only [column,LinearMap.sum_apply,bill_eq,sum_sub_distrib,← Finset.smul_sum,
    raised_eq,Complex.ofReal_add,add_smul,← sub_sub]
  rw [edge_accum (fun i => hit i Y),← number_eq]

theorem number_same (hy : Lies M Y) : total (number Y) = (M.card:ℝ)*total Y := by
  have he : number Y = (M.card:ℂ) • Y := by
    ext k
    by_cases hk : Y k = 0
    · simp [hk]
    simp [size,hy k hk]
  rw [he,total_smul,Complex.norm_natCast]

theorem two_fixed (hc : Control z u A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hK : K ≤ G)
    (hp : ∀ d ≤ 1, smallPrice z u A B d ≤ K + 4*credit u)
    (hne : M.Nonempty) (hm : M.card ≤ 2) (hy : Lies M Y) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G+4*credit (raised u)) * (M.card:ℝ) * total Y := by
  have hN : 1 ≤ (M.card:ℝ) := by exact_mod_cast card_pos.mpr hne
  have h := small_column hc hn hz hu hy hm
  have hcol : total (stripVac (column z u C Y)) ≤
      ∑ _i ∈ M, (K + 4*credit u)*total Y := h.trans (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hp _ (by have := degree_lt hi; omega)) (total_nonneg _))
  rw [sum_const,nsmul_eq_mul] at hcol
  have hsh : 0 ≤ Spin.shift := by norm_num [Spin.shift]
  rw [raise_column,map_sub]
  refine (add_le_add_left ((total_sub _ _).trans (add_le_add hcol (total_strip _))) _).trans ?_
  rw [total_smul,total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hsh,
    Complex.norm_ofNat,number_same hy,raised_eq]
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hN)) (total_nonneg Y)]

theorem bound (hc : Refined z u v A B C) (hn : 0 < n)
    (hz : 0 < z) (hz' : z^2 ≤ 1/2) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hK : K ≤ G)
    (hs : ∀ d ≤ 1, smallPrice z u A B d ≤ K + 4*credit u)
    (hp : ∀ d ≤ 4, Paths.reduced z u v A B d ≤ charge G K 3 d + 4*credit (raised u))
    (hy : Y 0 = 0) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G + 4*credit (raised u)) * total (number Y) := by
  refine project_sum hy ?_
  intro M hM y h
  rcases le_or_gt M.card 2 with hm|hm
  · exact two_fixed hc.1 hn hz hu hK hs hM hm h
  exact one_fixed hc hn hz hz' hq hu hu' hv hv' ha hb hK hp hM hm h

end Bilayer.Triplet.Cluster.Counted
