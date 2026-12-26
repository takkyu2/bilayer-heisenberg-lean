module

public import Bilayer.Triplet.Net

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

variable {z u : ℝ}

/-! # Monotonicity at fixed residual width and fixed joint mass -/

variable {U r b : ℝ}

private theorem net_split (hz : 0 < z) (u r b x : ℝ) :
    let y := r - b
    let q := stake z u
    let s := 3*q + y
    let p := q + b
    net z u r b - credit u * x =
    s + (6*q^2 + 6*q*y + y^2) + p + (2/3)*s^2 +
      (expMass s p)*(s^2/3)/(2*z^2) +
      (1+2*y+b+s^2)*b/(2*z^2) + credit u*(7*b-x) + credit u*(p+s^2) := by
  dsimp [net,vacuumBill,expMass,fall,stake,credit]
  field_simp
  ring

theorem net_mono (hz : 0 < z) (hu : u ∈ Set.Icc (0:ℝ) U) (hb : b ∈ Set.Icc (0:ℝ) r)
    {x : ℝ} (hx : x ≤ 7*b) :
    net z u r b - credit u * x ≤ net z U r b - credit U * x := by
  have hu₀ := hu.1
  have hu₁ := hu.2
  have hU := hu₀.trans hu₁
  have hb₀ := hb.1
  have hy := sub_nonneg.mpr hb.2
  have hn := sub_nonneg.mpr hx
  rw [net_split hz,net_split hz]
  dsimp [expMass,stake,credit]
  gcongr

private theorem two_split (hz : 0 < z) (s u b : ℝ) :
    doubleCost z s (stake z u+b) + fall z s b - credit u =
      1 + (1+2*s+(b+s^2)) * (1/(2*z^2)) + fall z s b := by
  unfold doubleCost expMass stake credit
  field_simp
  ring

theorem two_mono (hz : 0 < z) (hu : u ∈ Set.Icc (0:ℝ) U) (hb : b ∈ Set.Icc (0:ℝ) r) :
    let s := 3*stake z u + (r-b)
    let v := 3*stake z U + (r-b)
    doubleCost z s (stake z u+b) + fall z s b - credit u ≤
      doubleCost z v (stake z U+b) + fall z v b - credit U := by
  have hu₀ := hu.1
  have hu₁ := hu.2
  have hU := hu₀.trans hu₁
  have hb₀ := hb.1
  have hy := sub_nonneg.mpr hb.2
  dsimp only
  rw [two_split hz,two_split hz]
  unfold stake fall
  gcongr

end Bilayer.Triplet
