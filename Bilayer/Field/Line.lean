module

public import Bilayer.Field.Benefit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand.Film

open SquareBand SquareBand.Strip SquareBand.Bath SquareBand.Reflection SquareBand.Film
open SquareBand.Strip.Lanes SquareBand.Strip.Test
open SquareBand.Input.Plane
open Matrix Finset
open scoped Kronecker


def tilt (g : ℝ) := g * (6785/10000)

def base (g : ℝ) := (66877850 + g*5754500)/100000000

def floor (g : ℝ) := -4 * base g - g * (6785/10000)^2 / 2

/-- For each fixed g, eventually the tilted one-layer matrix has a
    real Rayleigh quotient strictly below the proposed floor. -/
theorem reject {g : ℝ} (hg : 0 ≤ g) :
    ∀ᶠ m : ℕ in atTop,
      ¬Rayleigh (closed (coef (1/2) 1) (m+1) - tilt g • source (m+1) (m+1))
        (floor g * (m+1:ℝ)^2) := by
  obtain ⟨T,ht⟩ := table_ok.realize
  refine exclude (coef_nonneg (by norm_num) (by norm_num)) ht.toMarch (centerBit 3)
    (family_tested plates) ?_
  have hc := cost_limit ht
  have hh := mul_le_mul_of_nonneg_left (benefit ht) (by unfold tilt; positivity : 0 ≤ tilt g)
  unfold tilt at *
  unfold floor base
  push_cast
  linarith only [hh,hc,hg]

end Bilayer.Field
