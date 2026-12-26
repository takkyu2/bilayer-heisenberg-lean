module

public import Spec

/-! Independent statement of the verified interval version. It uses the same
bulk states and order of limits as the original targets in Spec. -/
@[expose] public section
noncomputable section
open Filter Topology

namespace Bilayer.Target

def OrderInterval : Prop := ∀ g : ℝ, 0 ≤ g → g ≤ 18524/10000 →
  ∀ ω, Bulk g ω → 1/20000 ≤ bragg ω

def TransportInterval : Prop := ∀ g : ℝ, 0 ≤ g → g ≤ 18524/10000 →
  ∀ ω, Bulk g ω → ∀ a : Bool, ∃! D,
    Optical g ω (axis a) D ∧ 4 * bragg ω ^ 2 ≤ D ∧ 1/100000000 ≤ D

def StrongInterval : Prop := ∀ g : ℝ, 49752/10000 ≤ g →
  (∀ n, ∀ u v, Ground (box n g) u → Ground (box n g) v →
    ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u) ∧ UniformGap g (g-939/200) ∧
  (∀ J : ℝ, 0 < J → ∀ n, J * (g-939/200) ≤ E₁ J g n - E₀ J g n) ∧
  ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ a, Optical g ω (axis a) 0

def BoundaryInterval : Prop :=
  ∃ g ∈ Set.Icc (18524/10000 : ℝ) (49752/10000), g ∈ frontier ordered

def Certified : Prop :=
  Existence ∧ OrderInterval ∧ Drude ∧ TransportInterval ∧ StrongInterval ∧ BoundaryInterval

end Bilayer.Target
