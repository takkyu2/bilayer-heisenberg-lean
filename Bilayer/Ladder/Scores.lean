module

public import Bilayer.Ladder.Ledger

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}

variable {d U : Type} [Fintype d] [Fintype U] [DecidableEq d]
  {w : ℕ} [NeZero w] {T : Bool → U → Col w → Bath.Mat d} {ρ : Bool → Bath.Mat d}
  {q : U} {V : Bool → Col w → Bath.Mat d}


open Bilayer.Order

abbrev Far (w : ℕ) := Bool → Axis → Fin w → ℝ

def earning (x : Gains w) (y : Far w) (n : ℕ) (g : ℝ) (s : Bool) (a : Axis) : ℝ :=
  (∑ i, debit 1 1 (x.across s a i)) + weight g s * (∑ i, debit 2 1 (x.along s a i)) +
    (∑ i, debit 3 1 (y s a i)) + (∑ b, (debit n 68 (x.outer s a b) - tol))

def combined (x : Gains w) (y : Far w) (n : ℕ) (g : ℝ) :=
  (∑ a, earning x y n g false a) + ∑ a, earning x y n g true a

variable {P : Family n} {z : Fin n} {x : Gains w} {y : Far w}

def FarBound (V : Bool → Col w → Bath.Mat d) (ρ : Bool → Bath.Mat d) (y : Far w) :=
  ∀ s a i, y s a i ≤ raw V ρ s (dot (0 : Fin 3) i a * dot 2 i a)

theorem earn_le {g : ℝ} (hg : 0 ≤ g) (h : Audit V ρ z P x)
    (hy : FarBound V ρ y) (ht : Ready T ρ q V) (s : Bool) (a : Axis) :
    earning x y n g s a ≤ gainAt T ρ z P s g a := by
  have hw : 0 ≤ weight g s := by cases s <;> simp [weight,hg]
  unfold earning gainAt
  refine add_le_add (add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hw)) ?_) ?_
  · exact sum_le_sum fun i _ => ht.spin _ _ _ _ _ _ (h.across s a i)
  · exact sum_le_sum fun i _ => ht.spin _ _ _ _ _ _ (h.along s a i)
  · exact sum_le_sum fun i _ => ht.spin _ _ _ _ _ _ (hy s a i)
  · exact sum_le_sum fun b _ => ht.rim _ _ _ _ (P s b a).valid (h.outer s a b)

theorem income {g b : ℝ} {p : Bool → d → ℝ} (hg : 0 ≤ g)
    (h : Audit V (fun s => diagonal (p s)) z P x)
    (hy : FarBound V (fun s => diagonal (p s)) y) (hv : Good V p)
    (he : 8*w*b < combined x y n g) :
    ∀ᶠ l : ℕ in atTop, ∀ u : Wave (box l g), Ground (box l g) u → b < binding u := by
  obtain ⟨T,hr⟩ := hv.realize
  have hh (s) := sum_le_sum (s := univ) fun a _ => earn_le hg h hy hr s a
  unfold combined at he
  have hj := he.trans_le (add_le_add (hh false) (hh true))
  rw [tally] at hj
  apply Ladder.variational hg hr.toMarch z (family_tested P)
  linarith only [hj]

end Bilayer.Ladder
