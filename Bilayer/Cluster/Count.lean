module

public import Bilayer.Cluster.Norm

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Occupied sites and the logarithm of the ground polynomial -/

variable {M : Finset R} {x y : Poly R} {i : R}

theorem slab_hit (M : Finset R) (i : R) (x : Poly R) :
    slab M (hit i x) = if i ∈ M then slab M x else 0 := by
  ext k
  by_cases hm : occ k = M <;> by_cases hi : i ∈ M <;> simp [slab_apply,hit_apply,hm,hi]

theorem slab_away (M : Finset R) (i : R) (x : Poly R) :
    slab M (away i x) = if i ∈ M then 0 else slab M x := by
  rw [away_eq,map_sub,slab_hit]
  split <;> simp

theorem total_split (i : R) (x : Poly R) : total x = total (away i x) + total (hit i x) := by
  unfold total
  rw [← sum_add_distrib]
  exact sum_congr rfl fun M _ => by rw [slab_hit,slab_away]; split <;> simp

theorem total_away (i : R) (x : Poly R) : total (away i x) ≤ total x :=
  (le_add_of_nonneg_right (total_nonneg _)).trans_eq (total_split i x).symm

theorem total_hit (i : R) (x : Poly R) : total (hit i x) ≤ total x :=
  (le_add_of_nonneg_left (total_nonneg _)).trans_eq (total_split i x).symm

theorem total_strip (x : Poly R) : total (stripVac x) ≤ total x := by
  have he (M : Finset R) : slab M (stripVac x) = if M = ∅ then 0 else slab M x := by
    ext k
    by_cases hm : occ k = M
    · subst M
      by_cases hk : k = 0 <;> simp [slab_apply,hk]
    split <;> simp [slab_apply,hm]
  exact sum_le_sum fun M _ => by rw [he]; split <;> simp [amp_nonneg]

theorem slab_number (M : Finset R) (x : Poly R) :
    slab M (number x) = (M.card : ℂ) • slab M x := by
  ext k
  by_cases hm : occ k = M <;> simp [slab_apply,size,hm]

theorem total_number (x : Poly R) :
    total (number x) = ∑ M : Finset R, (M.card:ℝ) * amp (slab M x) := by
  simp [total,slab_number,amp_smul]

theorem total_number_eq (x : Poly R) : total (number x) = ∑ i, total (hit i x) := by
  rw [total_number]
  conv_rhs => unfold total; rw [sum_comm]
  simp [slab_hit,apply_ite amp,sum_ite_mem]

theorem total_le_number (h : x 0 = 0) : total x ≤ total (number x) := by
  rw [total_number]
  refine sum_le_sum fun M _ => ?_
  by_cases hM : M = ∅
  · subst M
    have he : slab ∅ x = 0 := by ext k; by_cases hk : k = 0 <;> simp [slab_apply,hk,h]
    simp [he]
  exact le_mul_of_one_le_left (amp_nonneg _) (by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr hM))

def cumulant (x : Poly R) : Poly R := ⟨fun k => weighted x k / (size k:ℂ)⟩

theorem hit_cumulant (hx : x 0 = 1) (i : R) : hit i (cumulant x) = activity i x := by
  ext k
  rw [hit_apply]
  split
  next hi =>
    change weighted x k / (size k:ℂ) = _
    have hne : k ≠ 0 := by rintro rfl; simp at hi
    rw [weighted_coeff hx hi,mul_div_cancel_left₀ _ (by exact_mod_cast (size_pos hne).ne')]
  next hi => exact (activity_zero hi x).symm

theorem number_cumulant (hx : x 0 = 1) : number (cumulant x) = weighted x := by
  simp only [number_eq,hit_cumulant hx,weighted_eq]

theorem total_weighted (hx : x 0 = 1) :
    total (weighted x) = ∑ i, total (activity i x) := by
  rw [← number_cumulant hx,total_number_eq]
  simp only [hit_cumulant hx]

end Bilayer.Triplet.Cluster
