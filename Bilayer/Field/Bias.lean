module

public import Bilayer.Field.Chain
public import XXZ.FilmComparison

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix

open scoped Kronecker

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


/-- A real homogeneous source in the rotated spin basis. -/
def source (n m : ℕ) : Bath.Mat (Grid n m) :=
  ∑ h, ∑ p, sideSpin p h 0

def magnet (j : Weights) (m : ℕ) (s : ℝ) : Half (Slots m) (Row m) :=
  ⟨(line j m).core - s • (∑ p, atOne p (letter 0)),(line j m).port⟩

theorem core_eq (j : Weights) [NeZero n] (m : ℕ) (s : ℝ) :
    (grow (magnet j m s) n).core = (grow (line j m) n).core - s • source n m := by
  simp only [grow,magnet,rung,map_sub,map_smul,map_sum,Finset.sum_sub_distrib,
    ← Finset.smul_sum,source,sideSpin]
  abel

theorem cut_field {j : Weights} (hj : ∀ a, 0 ≤ j a) {s u : ℝ}
    (hc : Rayleigh (closed j (n+1) - s • source (n+1) (n+1)) u) :
    Rayleigh (grow (magnet j (n+1) s) (n+1)).core (u-2*(n+1 : ℕ)*(∑ a, j a)) := by
  let B := lastIx (n+1)
  have hh := rows_bound (fun h : Fin (n+1) => edge_bound hj B 0 h h)
  have hv := rows_bound (fun p : Fin (n+1) => edge_bound hj p p B 0)
  have h := (hc.add hh).add hv
  convert h using 1
  · rw [core_eq,grow_edge hj,closed]
    simp_rw [fun h : Fin (n+1) => sum_next (n := n) (fun p q => edge j p q h h)]
    rw [sum_next (n := n) (fun i k => ∑ p : Fin (n+1), edge j p p i k),sum_add_distrib]
    unfold B
    abel
  · ring

theorem compare [NeZero m] {j : Weights} (hj : ∀ a, 0 ≤ j a) {s u : ℝ}
    (hc : Rayleigh (closed j (n+1) - s • source (n+1) (n+1)) (u*(n+1:ℝ)^2))
    {A B : Half (Slots (n+1)) Y}
    (ha : Controlled (root j) A) (hb : Controlled (root j) B) :
    Rayleigh ((grow (magnet j (n+1) s) m).strip A B)
      (m * (u*(n+1:ℝ) - 3 * ∑ a, j a)) := by
  refine chain (n:=n+1) (m:=m) (F:=magnet j (n+1) s) (p:=root j)
    (a:=u*(n+1:ℝ) - 3 * ∑ a, j a) ?_ (fun i => line_norm j i) ha hb
  apply (cut_field hj hc).mono
  rw [root_sum hj]
  push_cast
  exact le_of_eq (by ring)

end Bilayer.Field
