module

public import Bilayer.Marker.Increase
public import Bilayer.Paths.Fee

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


open Translation
variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}
variable {C Y T : BellVec n} {z u v A B r b t : ℝ}

open Spin Corner Paths

def tax (u v : ℝ) (M : Finset (Rung n)) (i j : Rung n) :=
  ((Corner.outside M i j ∩ M).card:ℝ)*(3*u/32) + busyCount (degree M i)*(3*v/32)

theorem sink_price (hz : 0 < z) (u v m l r b : ℝ) :
    (1/(6*q z)) * (b - (r+m)*stake z u - l*stake z v) +
      (r*u/8+m*(7*u/32)) + (1/2+l*(7*v/32)) =
        1/2 + (1/(6*q z))*b + (m*(3*u/32)+l*(3*v/32)) := by
  have hq := q_pos hz
  unfold stake
  field_simp
  ring

theorem sink_bound (hc : Refined z u v A B C)
    (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hj : j ∈ links i) (hm : j ∉ M) (hi : Filled i T) (hj' : Clear j T) :
    let S := Corner.outside M i j
    total (sink z j i (single j i (trimmed M i j C) * T) - shiftOut z u i j S M T) +
      (feeOut u S M T + vacantLoss v M i T) ≤
        (1/2 + (1/(6*q z))*singleMax z u A + tax u v M i j) * total T := by
  dsimp only
  let S := Corner.outside M i j \ M
  have hs : S ⊆ links j \ insert i M := spare j M inter_subset_left
  have hs₁ : i ∉ S := fun h => (Finset.mem_sdiff.mp (hs h)).2 (mem_insert_self _ _)
  have hs₂ : j ∉ S := fun h => link_ne (Finset.mem_sdiff.mp (hs h)).1 rfl
  have H := reserve_features hz u (link_ne hj) hs₁ hs₂
  have he := open_balance hc hn hz hu hv hj hm
  have ha : Isotropic (single j i (trimmed M i j C)) := by
    rw [trimmed_swap]; exact hc.1.trimmed_iso ..
  have hn₁ := (single_filled j i (trimmed M i j C)).add H.1
  have hn₂ : Clear i (single j i (trimmed M i j C) + reserve z u j S) := by
    rw [Clear,map_add,single_clear,H.2,add_zero]
  have h₁ := (match_prod hz (link_ne hj).symm hn₁ hn₂
    (reserve_iso_add z u hs₂ ha) hj' hi).1
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he.2 (by have := q_pos hz; positivity)) (total_nonneg _))
  rw [sink,LinearMap.comp_apply,shiftOut,outerPart,sub_neg_eq_add,← map_add,← map_add,← add_mul]
  unfold tax feeOut vacantLoss
  rw [← sink_price hz u v _ _ (S.card:ℝ) _]
  exact (add_le_add h₃ le_rfl).trans_eq (by dsimp only [S]; ring)

end Bilayer.Triplet.Cluster.Marker
