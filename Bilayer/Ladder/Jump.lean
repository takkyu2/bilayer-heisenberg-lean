module

public import Bilayer.Ladder.Index

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


def consecutive (n : ℕ) : Fin n × Bool ≃ Starts (2*(n+1)) 3 :=
  (splitSlot n).trans (finCongr (by omega))

theorem shift_sum {M : Type} [AddCommMonoid M] (f : Fin (2*(n+1)) → Fin (2*(n+1)) → M) :
    (∑ i : Starts (2*(n+1)) 3, f (index i 0) (index i 2)) =
      ∑ p : Span (n+1), ∑ b, f (slot (fromIx p) b) (slot (toIx p) b) := by
  rw [← (consecutive n).sum_comp (fun i => f (index i 0) (index i 2)),Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  have h₂ : index (consecutive n (i,b)) (2 : Fin 3) = slot (toIx (n:=n+1) i) b := by
    ext
    change 2*i.val + b.toNat + 2 = 2*(i.val+1) + b.toNat
    omega
  rw [h₂]
  rfl

theorem links_split (j : Weights) (g : ℝ) (h : Fin k) :
    links j g (2*(n+1)) h =
      (∑ p : Fin (n+1), g • edge j (slot p false) (slot p true) h h) +
      ∑ p : Span (n+1), ∑ b, edge j (slot (fromIx p) b) (slot (toIx p) b) h h := by
  unfold links
  congr 1
  · exact starts g (fun i k => edge j i k h h)
  exact shift_sum (fun i k => edge j i k h h)

end Bilayer.Ladder
