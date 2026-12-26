module

public import Bilayer.Marker.Lift
public import Bilayer.Cluster.Product

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

/-! # An isometric embedding for the sum over supports -/

omit [Fintype R] [DecidableEq R] in
theorem pad_injective : Injective (pad (R:=R)) := by
  intro k l h
  funext a
  exact congrFun h (some a)

@[simp] theorem amp_lift (x : Poly R) : amp (lift x) = amp x := by
  apply (sq_eq_sq₀ (amp_nonneg _) (amp_nonneg _)).mp
  rw [amp_sq,amp_sq]
  symm
  refine Fintype.sum_of_injective pad pad_injective _ _ ?_ ?_
  · intro k hk
    have hn : k none ≠ 0 := fun h => hk ⟨_,pad_eq k h⟩
    simp [lift_apply,hn]
  intro k
  rw [lift_apply,ite_eq_left (show pad k none = 0 by rfl)]
  rfl

theorem lift_slab (M : Finset R) (x : Poly R) :
    lift (slab M x) = slab (M.image some) (lift x) := by
  ext k
  by_cases h : k none = 0
  · have he : occ k = (occ (k ∘ some)).image some := by rw [← occ_pad,pad_eq k h]
    simp [lift_apply,h,slab_apply,he,(image_injective (Option.some_injective R)).eq_iff]
  simp [lift_apply,h,slab_apply]

@[simp] theorem total_lift (x : Poly R) : total (lift x) = total x := by
  unfold total
  symm
  refine Fintype.sum_of_injective _ (image_injective (Option.some_injective R)) _ _ ?_ ?_
  · intro M hM
    have he : slab M (lift x) = 0 := by
      ext k
      by_cases h : k none = 0
      · have hn : occ k ≠ M := fun e =>
          hM ⟨occ (k ∘ some), by rw [← occ_pad, pad_eq k h,e]⟩
        simp [slab_apply,hn]
      simp [slab_apply,lift_apply,h]
    simp [he]
  intro M
  rw [← lift_slab,amp_lift]

@[simp] theorem lift_hit (i : R) (x : Poly R) :
    lift (hit i x) = hit (some i) (lift x) := by
  ext k
  by_cases h : k none = 0 <;> simp [hit_apply,lift_apply,h]

theorem clear_lift (x : Poly R) : Clear none (lift x) := by
  ext k
  by_cases h : k none = 0 <;> simp [hit_apply,lift_apply,h]

theorem lift_filled (h : Filled i x) : Filled (some i) (lift x) := by
  rw [Filled,← lift_hit,h]

theorem lift_clear (h : Clear i x) : Clear (some i) (lift x) := by
  rw [Clear,← lift_hit,h,map_zero]

end Bilayer.Triplet.Cluster.Marker
