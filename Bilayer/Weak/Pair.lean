module

public import Bilayer.Weak.Slice
public import Bilayer.Resolution.Vanish

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n : ℕ} {g : ℝ} {P : Period} {v : Wave (plane n)} {u : Wave (box n g)}
  {F : Finset Cell} {a m : ℝ}

attribute [-instance] XY.configFintype

open Bilayer.Resolution

/-! # Polarization of the two planar spins -/

theorem signs_pair (σ : Config (box n g)) (i j : Site (plane n)) :
    2 * (sublatticeSign i.2 * sublatticeSign j.2) *
      (spin (σ (twoPlanes n (i,false))) * spin (σ (twoPlanes n (j,false))) +
        spin (σ (twoPlanes n (i,true))) * spin (σ (twoPlanes n (j,true)))) =
    contrast σ (planePos n i) * contrast σ (planePos n j) +
      together σ (planePos n i) * together σ (planePos n j) := by
  simp only [twoPlanes_apply,contrast,together,Resolution.sign,shade_plane]
  cases i.2 <;> cases j.2 <;> simp [sublatticeSign] <;> ring!

def power (u : Wave (box n g)) (f : Config (box n g) → Rung n → ℝ) (i j : Rung n) :=
  ∑ σ, ‖u σ‖^2 * (f σ i * f σ j)

theorem planes_sum (hg : 0 ≤ g) (hu : Ground (box n g) u) (i j : Site (plane n)) :
    sublatticeSign i.2 * sublatticeSign j.2 *
      (dotSpin u (twoPlanes n (i,false)) (twoPlanes n (j,false)) +
        dotSpin u (twoPlanes n (i,true)) (twoPlanes n (j,true))) =
    3/8 * (power u contrast (planePos n i) (planePos n j) +
      power u together (planePos n i) (planePos n j)) := by
  erw [isotropic_dot hg hu,isotropic_dot hg hu,C_eq,C_eq,power,power]
  simp only [sum_div,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  linear_combination (3/8 * ‖u σ‖^2) * signs_pair σ i j

theorem plane_pair (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (r : Rung n) (x y : Cell) :
    planeSample u false r x y + planeSample u true r x y =
    3/8 * (power u contrast (r + wrap n x) (r + wrap n y) +
      power u together (r + wrap n x) (r + wrap n y)) := by
  have h := planes_sum hg hu (spot n r x) (spot n r y)
  rw [spot_sign] at h
  simp only [spot,pos_index] at h
  unfold planeSample
  rw [← mul_add]
  exact h

end Bilayer.Weak
