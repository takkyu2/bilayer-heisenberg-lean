module

public import Bilayer.Loops.Batch

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

variable {s : Units} {t : ℝ} {T : Rows}

def fee (s : Units) (d : ℕ) : Rows → ℕ
  | [] => 0
  | e::T => payment s d e.2 (e::T)

def amount (s : Units) (d : ℕ) (T : Rows) :=
  ((groups (sortedRows T)).map (fee s d)).sum

theorem fee_le (h : Domain s z t) (d : ℕ) (ht : valid T) :
    t^d * total (value n z T) ≤ cash (fee s d T) := by
  cases T with
  | nil => simp [value,table,fee,cash]
  | cons e T =>
    apply payment_le h
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact List.Perm.refl _
    exact (show common _ _ from ht) _ hk

theorem bill_le (h : Domain s z t) (d : ℕ) (L : List Rows)
    (hl : ∀ T ∈ L, valid T) :
    t^d * total (value n z L.flatten) ≤ cash (L.map (fee s d)).sum := by
  have ht := h.nonneg
  induction L with
  | nil => simp [value,table,cash]
  | cons T L ih =>
    rw [List.flatten_cons,value_append,List.map_cons,List.sum_cons,cash_add]
    rw [List.forall_mem_cons] at hl
    exact (mul_le_mul_of_nonneg_left (total_add _ _) (by positivity : 0 ≤ t^d)).trans
      (by rw [mul_add]; exact add_le_add (fee_le h _ hl.1) (ih hl.2))

theorem amount_le (h : Domain s z t) (d : ℕ) (T : Rows) :
    t^d * total (value n z T) ≤ cash (amount s d T) := by
  have hi := bill_le (n:=n) h d _ (groups_valid (sortedRows T))
  rw [groups_flat,value_perm (sortedRows_perm T)] at hi
  exact hi

end Bilayer.Triplet.Cluster.Diagram.Loops
