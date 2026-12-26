module

public import Bilayer.Ladder.Scores
public import XXZ.FilmReading
public import XXZ.FilmInner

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

def triple (X : Type) : (X × X) × X ≃ (Fin 3 → X) where
  toFun p j := if j = 0 then p.1.1 else if j = 1 then p.1.2 else p.2
  invFun x := ((x 0,x 1),x 2)
  left_inv p := by simp
  right_inv x := by funext j; fin_cases j <;> rfl

omit [NeZero w] in
theorem scheme_three (s : Bool) (x : Board w 3) :
    Strip.scheme V s 3 x = V s (x 0) * (V (!s) (x 1) * V s (x 2)) := by
  have eq : Strip.shift s 2 = s := by cases s <;> rfl
  simp [Strip.scheme,List.ofFn_succ,eq]

omit [NeZero w] in
theorem far_trace (s : Bool) (h : (ρ s).PosSemidef) (a : Axis) (i : Fin w) :
    raw V ρ s (dot (0 : Fin 3) i a * dot 2 i a) =
      Strip.Transfer.inner (send (V (!s)) (V (!s)) (send (V s) (hit a i (V s)) (ρ s)))
        (receive (V s) (hit a i (V s)) 1) := by
  rw [raw,act_trace _ h,act_mul,← send_join,← join_trace,send,trace_sum,← (triple (Col w)).sum_comp]
  refine sum_congr rfl fun x _ => ?_
  simp [act_dot,scheme_three,trigger,triple,hit,Strip.join,mul_assoc]
  ring

variable {r : ℕ} {p : Rows} {ts : Slices} {C : Col w → Bath.Mat (Fin r)}
  {σ : Bath.Mat (Fin r)}

omit [NeZero w] in
theorem go_twice (ht : Labeled r ts C (initial w)) (hp : Reading true 1 σ p)
    (hw : 2^w*4 ≤ 16) (hi : physicalOK r true p ts (initial w) = true) :
    Reading true 2 (send C C σ) (closedStep r true p ts (initial w)) := by
  have hg : r*1 ≤ 2^5 := by have := ht.size; omega
  exact ⟨((ht.all true).inspected (ht.all true) ht.size hw hg hp.length hi).length,
    (ht.all true).gauge (ht.all true) ht.size hw hg hp.length hi 0 hp.gauge⟩

end Bilayer.Ladder
