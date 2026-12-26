module

public import Bilayer.Quadratic
public import Bilayer.Gaussian

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

open RP

/-! # Polarizing the Gaussian bound with a low-energy vector

The edge source d has divergence a, including the reversal of sign on
the B sublattice. The first inequality below also applies at a genuine
ground vector. The second rotates the measurement to the transverse axis.
-/

def Drives (P : Period) (d : Link P → ℝ) (a : Site P → ℝ) : Prop :=
  ∀ v : Wave P, 2 * work d v = prodR (diagonalSpin (mode a) v) v

theorem polarize {u : Wave (box n g)} (hu : Ground (box n g) u)
    {d : Link (box n g) → ℝ} {a : Site (box n g) → ℝ}
    (ha : Drives (box n g) d a) (w v : Wave (box n g)) (t : ℝ) :
    t * prodR (diagonalSpin (mode a) w) v ≤
      E u w + E u v + t^2 * price (P:=box n g) d * (mass w + mass v) := by
  have h₁ := gaussian_t hu d (w+v) t
  have h₂ := gaussian_t hu d (w-v) (-t)
  have hb := diag_cross (mode a) w v
  rw [← ha, ← ha] at hb
  have h := add_le_add h₁ h₂
  change t * _ + -t * _ ≤ E _ _ + _ + (E _ _ + _) at h
  linear_combination h / 2 - t * hb / 4 + E_para u w v / 2 +
    t^2 * price (P:=box n g) d * mass_para w v / 2

theorem transverse {u : Wave (box n g)} (hu : Ground (box n g) u)
    {d : Link (box n g) → ℝ} {a : Site (box n g) → ℝ}
    (ha : Drives (box n g) d a) (w y : Wave (box n g)) (s : ℝ) {h : ℝ} (hh : 0 < h) :
    s * prodR (B a w) y ≤ E u y + E u w / h^2 +
      s^2 * price (P:=box n g) d * (mass w + h^2 * mass y) := by
  have ht := polarize hu ha (turn w) ((h:ℂ) • (-Complex.I • turn y)) (s*h)
  rw [prodR_scale,B_contact,E_real,E_scale,norm_neg,Complex.norm_I,one_pow,one_mul,
    E_turn,E_turn,turn_mass,scaleR_mass,mass_scale,norm_neg,Complex.norm_I,one_pow,
    one_mul,turn_mass] at ht
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hh)).mp
  rw [mul_add,mul_add,mul_div_cancel₀ _ (pow_ne_zero 2 hh.ne')]
  linarith only [ht]

/-- The ordinary susceptibility estimate, with the best constant furnished
by the quadratic perturbation. No positive spectral gap is assumed here. -/
theorem susceptibility {u : Wave (box n g)} (hu : Ground (box n g) u)
    {d : Link (box n g) → ℝ} {a : Site (box n g) → ℝ}
    (ha : Drives (box n g) d a) (v : Wave (box n g)) (s : ℝ) :
    s * prodR (diagonalSpin (mode a) u) v ≤ E u v + s^2 * price (P:=box n g) d := by
  have h₀ : E u u = 0 := by simp [E,L,excitation_ground hu,prodR]
  let p := price (P:=box n g) d
  have aux : ∀ t : ℝ, 0 < t →
      s * prodR (diagonalSpin (mode a) u) v ≤ E u v + s^2 * p * (1 + t^2 * mass v) := by
    intro t ht
    have h := polarize hu ha u ((t:ℂ) • v) (s*t)
    rw [prodR_scale,E_real,h₀,hu.1,scaleR_mass] at h
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp
    dsimp only [p]
    linarith only [h]
  have ht : Tendsto (fun t : ℝ => E u v + s^2 * p * (1+t^2 * mass v)) (𝓝[>] 0)
      (𝓝 (E u v + s^2 * p)) := by
    have hc : Continuous (fun t : ℝ => E u v + s^2 * p * (1+t^2 * mass v)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun t ht => aux t ht)

end Bilayer.Response
