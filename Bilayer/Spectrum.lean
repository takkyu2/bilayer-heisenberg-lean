module

public import Bilayer.OpticalGap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer
open Translation Ward

/-! # Rayleigh bounds from the nonzero spectrum -/

variable {P : Period} {g δ : ℝ} {n : ℕ}

theorem coordinate_eq (U : Ward.Basis P) (i : Config P) (v : Wave P) :
    coordinate U v i = pairing (U.val *ᵥ Pi.single i 1) v := by
  have h := pairing_adjoint (U.val)ᴴ (Pi.single i 1) v
  rw [Matrix.conjTranspose_conjTranspose] at h
  rw [← h]
  simp [pairing, coordinate, Pi.single_apply, ite_mul]

theorem gap_of_eigen (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u)
    (h : ∀ (ε : ℝ) (v : Wave (box n g)), 0 < ε → v ≠ 0 →
      excitation (box n g) u *ᵥ v = (ε : ℂ) • v → δ ≤ ε) :
    RayleighGap (box n g) u δ := by
  intro v ho
  obtain ⟨U,E,hE,he⟩ := spectral_basis hu
  have hm : mass v = ∑ i, ‖coordinate U v i‖^2 := by
    have heq := diagIn_quadratic U (fun _ => 1) v
    simpa only [diagIn_one,Matrix.one_mulVec,pairing_self,Complex.ofReal_re,one_mul] using heq
  rw [he,diagIn_quadratic,hm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let w := U.val *ᵥ Pi.single i 1
  obtain ⟨hw,hwe⟩ := col_eigen U E i
  rw [← he] at hwe
  rcases (hE i).eq_or_lt with hz|hp
  · have hmin : Minimizes (energy (box n g) u) w := by
      have heq := excitation_residue (box n g) u w
      rw [← hz,Complex.ofReal_zero,zero_smul] at hwe
      change excitation (box n g) u *ᵥ w = 0 at hwe
      rw [hwe,pairing_zero_right,Complex.zero_re] at heq
      unfold Minimizes
      linarith
    obtain ⟨z,hz'⟩ := box_line hg hu w hmin
    rw [coordinate_eq, show U.val *ᵥ Pi.single i 1 = z • u from hz',pairing_scale_left,ho]
    simp
  · exact mul_le_mul_of_nonneg_right (h _ _ hp hw hwe) (sq_nonneg _)

end Bilayer
