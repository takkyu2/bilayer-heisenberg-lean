module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Sequences

/-!
# Bipartite spin-1/2 exchange, with five weighted bond types

Modified from HoneycombLean/Model.lean. The cell is now a vertical rung.
The two labels are the checkerboard colours, not physical layer numbers.
The x Pauli operator is diagonal in this basis. The z Pauli operator flips a bit.
-/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

abbrev Cell := ℤ × ℤ

/-- A finite quotient with two sites per cell. The switch is used only to
encode a single plane in a primitive two-site unit cell at zero rung coupling. -/
structure Period where
  G : Type
  [group : AddCommGroup G]
  [finite : Fintype G]
  projection : Cell →+ G
  onto : Function.Surjective projection
  mono : Bool
  w : Fin 5 → ℝ
  nn : ∀ d, 0 ≤ w d

attribute [instance] Period.group Period.finite
abbrev Cells (P : Period) := P.G
abbrev Site (P : Period) := Cells P × Bool
abbrev Config (P : Period) := Site P → Bool
abbrev Wave (P : Period) := Config P → ℂ
def q (P : Period) : Cell →+ Cells P := P.projection

def Large (P : Period) (n : ℕ) : Prop :=
  ∀ v : Cell, |v.1| ≤ (n : ℤ) → |v.2| ≤ (n : ℤ) → q P v = 0 → v = 0

def step (P : Period) : Fin 5 → Cell :=
  ![(0,0), (1,0), (0,1), if P.mono then (1,1) else (-1,0), (0,-1)]

def exchange (P : Period) (r : Cells P) (d : Fin 5) : Equiv.Perm (Site P) :=
  Equiv.swap (r, false) (r - q P (step P d), true)

def mass {P : Period} (ψ : Wave P) : ℝ := ∑ σ, ‖ψ σ‖ ^ 2

/-- Weighted swap sum. The physical quadratic form including its scalar term
is given by `physical`. -/
def energy (P : Period) (ψ : Wave P) : ℝ :=
  ∑ r : Cells P, ∑ d : Fin 5, P.w d *
    ∑ σ : Config P, (conj (ψ σ) * ψ (σ ∘ exchange P r d)).re

def weight (P : Period) : ℝ := ∑ _r : Cells P, ∑ d, P.w d

def physical (J : ℝ) (P : Period) (ψ : Wave P) : ℝ :=
  J * (energy P ψ / 2 - weight P * mass ψ / 4)

def Ground (P : Period) (ψ : Wave P) : Prop :=
  mass ψ = 1 ∧ ∀ φ : Wave P, mass φ = 1 → energy P ψ ≤ energy P φ

/-- Sufficient for the first three directions to connect all sites.
Not imposed on physical zero-coupling bilayers. -/
class Active (P : Period) : Prop where
  first : ∀ d : Fin 5, d.val < 3 → 0 < P.w d

def spin (b : Bool) : ℝ := if b then 1 else -1

def stagger (P : Period) (σ : Config P) (r : Cell) : ℝ :=
  spin (σ (q P r, false)) - spin (σ (q P r, true))

def Q (F : Finset Cell) (P : Period) (ψ : Wave P) : ℝ :=
  (∑ σ, ‖ψ σ‖ ^ 2 * (∑ r ∈ F, stagger P σ r) ^ 2) / (16 * (F.card : ℝ) ^ 2)

abbrev Word := List (Cell × Bool) × List (Cell × Bool)
abbrev State := Word → ℂ

def project (P : Period) (i : Cell × Bool) : Site P := (q P i.1, i.2)

def flip (P : Period) (l : List (Cell × Bool)) (σ : Config P) : Config P :=
  fun i => xor (σ i) (decide (Odd ((l.map (project P)).count i)))

def localState (P : Period) (ψ : Wave P) (w : Word) : ℂ :=
  ∑ σ : Config P, conj (ψ σ) *
    ((w.1.map (fun i => spin (σ (project P i)))).prod : ℝ) * ψ (flip P w.2 σ)

def corr (ω : State) (r s : Cell) : ℝ :=
  ((ω ([(r,false), (s,false)], [])).re - (ω ([(r,false), (s,true)], [])).re -
   (ω ([(r,true), (s,false)], [])).re + (ω ([(r,true), (s,true)], [])).re) / 16

def moment (ω : State) (F : Finset Cell) : ℝ :=
  (∑ r ∈ F, ∑ s ∈ F, corr ω r s) / (F.card : ℝ) ^ 2

def bragg (ω : State) : ℝ :=
  sInf {x | ∃ F : Finset Cell, F.Nonempty ∧ x = moment ω F}

def Folner (D : ℕ → Finset Cell) : Prop :=
  (∀ n, (D n).Nonempty) ∧ ∀ r : Cell,
    Tendsto (fun n => (((D n).map (Equiv.addLeft r).toEmbedding \ D n).card : ℝ) /
      (D n).card) atTop (𝓝 0)

theorem ground_iff_physical {J : ℝ} (hJ : 0 < J) {P : Period} {ψ : Wave P} :
    Ground P ψ ↔ mass ψ = 1 ∧ ∀ φ, mass φ = 1 → physical J P ψ ≤ physical J P φ := by
  apply and_congr_right
  intro h
  refine forall_congr' fun φ => imp_congr_right fun hφ => ?_
  rw [physical, physical, h, hφ, mul_le_mul_iff_right₀ hJ, sub_le_sub_iff_right,
    div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)]

end Bilayer
