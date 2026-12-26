module

public import Bilayer.Below.Contact.Stencil

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp.Contact
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m k : ℕ} {s : Weighted.Units} {z t : ℝ}
variable {α β : Cell → R} {D : Finset R} {V W : Plan} {p r : ℕ}


open Slices

/-- The signed prefix is left untouched. The prices here apply only
to the omitted terms of orders strictly greater than m. -/
def Test (s : Units) (v : List (ℕ × ℕ)) (h k : ℕ) (F : ℕ → Rows)
    (T : Records) (rev : Bool) (L : List ℕ) (m e : ℕ) :=
  let X := fresh h (xs T)
  let Y := fresh h (ys T)
  let Z := fresh h (ws T)
  let U := reprice (separate (early k F))
  let H := later k (rawLoss X Y Z)
  Check s v (if rev then Y else X) (if rev then X else Y) Z U H L m e

theorem both {c : Chart} {T : Records} {v : List (ℕ × ℕ)} {h e : ℕ}
    {L K : List ℕ} {F : ℕ → Rows}
    (hc : Ready c T) (hf : c.Fits n) (hd : Domain s z t)
    (hp : Test s v h k F T false L m e)
    (hq : Test s v h k F T true K m e) :
    TailBound z t n (forward v h k F T) L m e ∧
    TailBound z t n (backward v h k F T) K m e := by
  obtain ⟨ha,hb,_⟩ := hc.ends
  have hx := side_reprice (side_bands ha h)
  have hy := side_reprice (side_bands hb h)
  have px : Paid s n z t (fresh h (xs T)) := paid_reprice hd _ _
  have py : Paid s n z t (fresh h (ys T)) := paid_reprice hd _ _
  have hz := (paid_cutZ hd n (fresh h (ws T))).append (paid_matched hf hd hx hy px py).1
  have hw : Paid s n z t (later k (rawLoss (fresh h (xs T)) (fresh h (ys T)) (fresh h (ws T)))) :=
    fun a he => hz a (List.mem_filter.mp he).1
  unfold Test at hp hq
  simp only [Bool.false_eq_true,↓reduceIte] at hp hq
  unfold forward backward channel
  simp only [show Nat.beq origin origin = true by decide,show Nat.beq right origin = false by decide,
    Bool.false_eq_true,↓reduceIte]
  exact ⟨tail_ok hd (Or.inr rfl) hw hp origin,tail_ok hd (Or.inl rfl) hw hq right⟩

end Bilayer.Triplet.Cluster.Stamp.Contact
