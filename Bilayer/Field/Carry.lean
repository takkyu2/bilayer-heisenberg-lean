module

public import Bilayer.Field.Slant

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [local instance 2000] XY.configFintype

open SquareBand.Film SquareBand.Bath

/-- Lift a bound from complex unit vectors back to the real chain,
    including zero without a division-by-mass hypothesis. -/
theorem unnormalize (M : SquareBand.Bath.Mat (Grid (L+3) (L+3))) {a : ℝ}
    (hn : ∀ φ : XY.Wave (XY.Site L), XY.mass φ = 1 → a ≤ (XY.ev φ (loadGrid L M)).re) :
    Rayleigh M a := by
  rw [← move_rayleigh (flat L)]
  intro x
  let ψ : XY.Wave (XY.Site L) := fun σ => x σ
  obtain ⟨φ,hφ,he⟩ := XY.pure_normalize ψ
  have hv (A : XY.Op (XY.Site L)) : (XY.ev ψ A).re = XY.mass ψ * (XY.ev φ A).re := by
    rw [← XY.moment_pure,he,← XY.moment_pure,← Complex.re_ofReal_mul]
    simp only [XY.moment,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
    simp only [mul_left_comm (XY.mass ψ : ℂ)]
  have hh := (mul_le_mul_of_nonneg_left (hn _ hφ) (XY.mass_nonneg ψ)).trans_eq
    (hv (loadGrid L M)).symm
  rw [mul_comm,show XY.mass ψ = x ⬝ᵥ x from real_norm x] at hh
  exact hh.trans_eq (real_value x (move (flat L) M))

theorem from_ground (h : side n = L+3) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hb : binding u ≤ base g) :
    Rayleigh (closed (coef (1/2) 1) (L+3) - tilt g • source (L+3) (L+3))
      (floor g * (L+3:ℝ)^2) := by
  refine unnormalize (L:=L) _ fun φ hφ => le_trans ?_ (normalized h hg hu φ hφ)
  exact mul_le_mul_of_nonneg_right (by unfold floor; linarith) (sq_nonneg _)

end Bilayer.Field
