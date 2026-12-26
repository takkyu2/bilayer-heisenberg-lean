module

public import Bilayer.Gates.Annotated

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

variable {l : List Ticket}

theorem Rates.minus (hx : Rates α (fun _ => True) l x) :
    Rates α (fun _ => True) l (-x) := by
  induction hx with
  | nil => simp only [neg_zero]; exact .nil
  | @cons x y a l ha _ _ ih =>
    rw [neg_add]
    refine .cons (x:=-x) ⟨?_,by simpa using ha.2⟩ trivial ih
    intro k hk
    rw [Filled,map_neg,ha.1 k hk]

def reversed (A : Ledger) : Ledger :=
  A.map fun a => ⟨negate a.term,a.costs⟩

theorem Supported.minus {A : Ledger} (ha : Supported s n z t A) :
    Supported s n z t (reversed A) := by
  intro d hd
  obtain ⟨a,he,rfl⟩ := List.mem_map.mp hd
  change Rates _ _ (a.costs s) ((negate a.term).eval n z t)
  rw [eval_negate]
  exact (ha a he).minus

@[simp] theorem terms_minus (A : Ledger) :
    terms (reversed A) = flipSign (terms A) := by
  simp [terms,reversed,flipSign,negate,comp_def]

end Bilayer.Triplet.Cluster.Diagram.Gates
