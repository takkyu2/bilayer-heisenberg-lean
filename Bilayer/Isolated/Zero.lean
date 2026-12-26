module

public import Bilayer.Weak.Jump
public import XXZ.Atlas.Credit
public import XXZ.AtlasEnergy

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order


/-! # The checked isotropic single-layer detection and its bilayer consequences -/

theorem detection : Detection :=
  XY.Square.Dots.Atlas.Invoice.detects XY.Square.Dots.Atlas.Singlet.credit

theorem zero_minimum {ω : State} (h : Bulk 0 ω) :
    27/20000 ≤ bragg ω :=
  order_of_detection detection h

theorem positive_minimum {b : ℝ} (hb : b < 27/10000) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ω, Bulk g ω → b ≤ bragg ω :=
  Weak.small_positive detection hb

theorem closed_minimum :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ δ → ∀ ω, Bulk g ω →
      27/20000 ≤ bragg ω :=
  Weak.interval detection

theorem strict_jump {ω : State} (h : Bulk 0 ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ξ, Bulk g ξ →
      bragg ω + 27/40000 ≤ bragg ξ :=
  Weak.lower_near h (by linarith [zero_minimum h])

end Bilayer.Isolated
