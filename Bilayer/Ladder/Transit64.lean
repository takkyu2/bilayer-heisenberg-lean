module

public import Bilayer.Ladder.Transit
public import Bilayer.Ladder.Room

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


open SquareBand.Strip.Transfer SquareBand.Strip.Lanes

variable {r : ℕ} {p : Rows} {ts : Slices} {C : Col w → Bath.Mat (Fin r)}
  {σ : Bath.Mat (Fin r)}

omit [NeZero w] in
theorem go_twice64 (ht : Labeled64 r ts C (initial w)) (hp : Reading64 true 1 σ p)
    (hw : 2^w*4 ≤ 16) (hi : physicalOK64 r true p ts (initial w) = true) :
    Reading64 true 2 (send C C σ) (closedStep64 r true p ts (initial w)) := by
  have hg : r*1 ≤ 2^6 := by have := ht.size; omega
  exact ⟨((ht.all true).inspected64 (ht.all true) ht.size hw hg hp.length hi).length,
    (ht.all true).gauge64 (ht.all true) ht.size hw hg hp.length hi 0 hp.gauge⟩

end Bilayer.Ladder
