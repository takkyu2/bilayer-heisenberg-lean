module

public import Bilayer.Bulk
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Independent statements for the bilayer problem

This module declares no solution theorem. Energies in the resolvent and
frequencies are in units of J. D in Optical is the dimensionless Dα / J.
The density observable in the x basis is half a single bit flip.
-/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace Bilayer
open Translation

def swapMatrix (P : Period) : Matrix (Config P) (Config P) ℂ :=
  Matrix.of fun σ τ => ∑ r : Cells P, ∑ d : Fin 5,
    if σ ∘ exchange P r d = τ then (P.w d : ℂ) else 0

/-- The same operator is used for the gap, the ground vectors and the response. -/
def Hamiltonian (J : ℝ) (P : Period) : Matrix (Config P) (Config P) ℂ :=
  ((J : ℂ) / 2) • swapMatrix P - ((J : ℂ) * (weight P : ℂ) / 4) • 1

/-- (H - ⟨H⟩)/J on a normalized vector. -/
def excitation (P : Period) (u : Wave P) : Matrix (Config P) (Config P) ℂ :=
  Matrix.of fun σ τ => (swapMatrix P σ τ - (if σ = τ then (energy P u : ℂ) else 0)) / 2

/-- Spectral gap in the full spin space, by the variational characterization.
A second orthogonal ground vector would make every positive bound fail. -/
def UniformGap (g δ : ℝ) : Prop :=
  ∀ n (u : Wave (box n g)), Ground (box n g) u →
    ∀ v : Wave (box n g), pairing u v = 0 →
      δ * mass v ≤ (pairing v (excitation (box n g) u *ᵥ v)).re

/-- Physical energy of the lowest level and of the next one, counting multiplicity. -/
def E₀ (J g : ℝ) (n : ℕ) : ℝ :=
  sInf {e | ∃ u : Wave (box n g), mass u = 1 ∧ e = physical J (box n g) u}

def E₁ (J g : ℝ) (n : ℕ) : ℝ :=
  sInf {e | ∃ u v : Wave (box n g), Ground (box n g) u ∧ mass v = 1 ∧
    pairing u v = 0 ∧ e = physical J (box n g) v}

/- Adapted from HoneycombLean/Optics.lean (Apache-2.0).
Now the two spins are at the very same planar position. -/
def phase (α : ℝ × ℝ) (r : Cell) (_b : Bool) : ℝ := α.1 * r.1 + α.2 * r.2

def axis (a : Bool) : ℝ × ℝ := if a then (0,1) else (1,0)

def density (P : Period) (ψ : Wave P) (α : ℝ × ℝ) (p : ℝ) (m : ℕ) : Wave P :=
  fun σ => ∑ r ∈ square m, ∑ b : Bool,
    Complex.exp (Complex.I * ↑(p * phase α r b)) * ψ (flip P [(r,b)] σ) / 2

def spectral (P : Period) (ψ v : Wave P) (ν : ℝ) : ℝ :=
  let L := excitation P ψ
  let R := L * (L ^ 2 + ((ν : ℂ) ^ 2) • (1 : Matrix (Config P) (Config P) ℂ))⁻¹
  (∑ σ, conj (v σ) * (R.mulVec v) σ).re

/-- Longitudinal density response. Summing the two momenta includes the
Kubo factor two. There are two physical spins per cell in the window. -/
def response (P : Period) (ψ : Wave P) (α : ℝ × ℝ) (ν p : ℝ) (m : ℕ) : ℝ :=
  ν ^ 2 * (spectral P ψ (density P ψ α p m) ν +
           spectral P ψ (density P ψ α (-p) m) ν) /
    (2 * ((square m).card : ℝ) * p ^ 2)

def ProbeLimit (g : ℝ) (ω : State) (α : ℝ × ℝ) (ν p : ℝ) (m : ℕ) (x : ℝ) : Prop :=
  ∀ (N : ℕ → ℕ) (ψ : ∀ k, Wave (box (N k) g)), Approaches g N ψ ω →
    Tendsto (fun k => response (box (N k) g) (ψ k) α ν p m) atTop (𝓝 x)

def PlaneLimit (g : ℝ) (ω : State) (α : ℝ × ℝ) (ν p y : ℝ) : Prop :=
  ∃ h : ℕ → ℝ, (∀ m, ProbeLimit g ω α ν p m (h m)) ∧ Tendsto h atTop (𝓝 y)

def LongLimit (g : ℝ) (ω : State) (α : ℝ × ℝ) (ν z : ℝ) : Prop :=
  ∃ h : ℝ → ℝ, (∀ p, 0 < p → PlaneLimit g ω α ν p (h p)) ∧ Tendsto h (𝓝[>] 0) (𝓝 z)

/-- Thermodynamic limit first, cutoff removal second, p → 0 third, ν → 0 last.
One positive measure represents the strictly positive energy part. -/
def Optical (g : ℝ) (ω : State) (α : ℝ × ℝ) (D : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, (∀ ν, 0 < ν → LongLimit g ω α ν (f ν)) ∧
    Tendsto f (𝓝[>] 0) (𝓝 D) ∧
    ∃ μ : MeasureTheory.Measure ℝ, MeasureTheory.IsFiniteMeasure μ ∧ μ (Set.Iic 0) = 0 ∧
      ∀ ν : ℝ, 0 < ν → f ν = D + ∫ E, ν ^ 2 / (ν ^ 2 + E ^ 2) ∂μ

/-- Order for all bulk accumulation points of the prescribed selection. -/
def ordered : Set ℝ := {g | 0 ≤ g ∧ ∀ ω, Bulk g ω → 0 < bragg ω}

namespace Target

def Existence : Prop := ∀ g : ℝ, 0 ≤ g →
  (∀ n, ∃ u, Selected n g u) ∧ (∃ ω, Bulk g ω) ∧
  ∀ ω, Bulk g ω → ∀ D, Folner D → Tendsto (fun m => moment ω (D m)) atTop (𝓝 (bragg ω))

def Order : Prop := ∀ g : ℝ, 0 ≤ g → g ≤ 99/50 → ∀ ω, Bulk g ω →
  1/20000 ≤ bragg ω ∧ (g ≤ 19/10 → 1/2500 ≤ bragg ω) ∧
    (3/10 ≤ g → g ≤ 3/2 → 1/1000 ≤ bragg ω)

def Drude : Prop := ∀ g : ℝ, 0 ≤ g → g ≤ 99/50 → ∀ ω, Bulk g ω →
  ∀ a : Bool, ∃ D, Optical g ω (axis a) D ∧ 4 * bragg ω ^ 2 ≤ D

def Strong : Prop := ∀ g : ℝ, 47/10 ≤ g →
  (∀ n, ∀ u v, Ground (box n g) u → Ground (box n g) v →
    ∃ c : ℂ, ‖c‖ = 1 ∧ v = c • u) ∧ UniformGap g (g-939/200) ∧
  (∀ J : ℝ, 0 < J → ∀ n, J * (g-939/200) ≤ E₁ J g n - E₀ J g n) ∧
  ∀ ω, Bulk g ω → bragg ω = 0 ∧ ∀ a, Optical g ω (axis a) 0

def Boundary : Prop := ∃ g ∈ Set.Icc (99/50 : ℝ) (47/10), g ∈ frontier ordered

def Full : Prop := Existence ∧ Order ∧ Drude ∧ Strong ∧ Boundary

end Target
end Bilayer
