module

public import Bilayer.Gates.Compute

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Gates
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows} {a b : Item}
variable {α : Cell → R} {x y : Poly R}

namespace Deep

def union (L : List ℕ) (a b : Ticket) :=
  L.filter fun k => a.1.contains k || b.1.contains k

def meet (L : List ℕ) (fee : ℕ → ℕ → ℕ) (a b : Ticket) : List Ticket :=
  if clash a b then [] else [(union L a b, fee a.2 b.2)]

def subtotal (L : List ℕ) (fee : ℕ → ℕ → ℕ) (l r : List Ticket) : List Ticket :=
  collect (l.flatMap fun a => r.flatMap (meet L fee a))

variable {P Q : Poly R → Prop} {l r : List Ticket} {L : List ℕ}

theorem occupied {a b : Ticket} (ha : Covered α a x) (hb : Covered α b y)
    {k : ℕ} (hk : k ∈ union L a b) : Filled (α (pt k)) (x*y) := by
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp hk).2 with h|h
  · exact (ha.1 k (List.contains_iff_mem.mp h)).mul _
  exact (hb.1 k (List.contains_iff_mem.mp h)).mul_right _

theorem products (hx : Rates α P l x) (hy : Rates α Q r y) (f : Poly R → Poly R)
    (fee : ℕ → ℕ → ℕ) (hf : f 0 = 0) (hs : ∀ u v, f (u+v) = f u + f v)
    (hp : ∀ k ∈ L, ∀ u, Filled (α (pt k)) u → Filled (α (pt k)) (f u))
    (ht : ∀ {d e u v}, P u → Q v → total u ≤ cash d → total v ≤ cash e →
      total (f (u*v)) ≤ cash (fee d e)) :
    Rates α (fun _ => True) (subtotal L fee l r) (f (x*y)) := by
  apply Rates.collect (fun _ _ => trivial)
  induction hx with
  | nil => simp only [zero_mul,hf,List.flatMap_nil]; exact .nil
  | @cons u _ a _ ha hu _ ih =>
    rw [List.flatMap_cons,add_mul,hs]
    apply Rates.append _ ih
    clear ih
    induction hy with
    | nil => simp only [mul_zero,hf,List.flatMap_nil]; exact .nil
    | cons hb hv _ ih =>
      rw [List.flatMap_cons,mul_add,hs]
      apply Rates.append _ ih
      rw [meet]
      split
      next h =>
        rw [overlap_mul ha hb h,hf]
        exact .nil
      next =>
        exact Rates.one ⟨fun k hk => hp k (List.mem_filter.mp hk).1 _ (occupied ha hb hk),
          ht hu hv ha.2 hb.2⟩ trivial

end Deep

end Bilayer.Triplet.Cluster.Diagram.Gates
