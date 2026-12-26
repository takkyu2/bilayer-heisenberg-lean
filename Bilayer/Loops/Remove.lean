module

public import Bilayer.Loops.Strand

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

/-- Remove the member of a pairing incident to a given label.
The fallback case is never used for a label in the support. -/
def pick (a : ℕ) : Pairs → ℕ × Pairs
  | [] => (a,[])
  | (k,l)::V =>
    if a == k then (l,V)
    else if a == l then (k,V)
    else let (p,U) := pick a V; (p,(k,l)::U)

theorem pick_ok (f : ℕ → R) {a : ℕ} {T : Pairs} (h : a ∈ ends T) :
    (ends T).Perm (a::(pick a T).1::ends (pick a T).2) ∧
    chord f T = metric (f a) (f (pick a T).1) * chord f (pick a T).2 := by
  induction T with
  | nil => simp [ends] at h
  | cons p T ih =>
    obtain ⟨k,l⟩ := p
    by_cases hk : a = k
    · subst k
      simp [pick,ends,chord]
    by_cases hl : a = l
    · subst l
      simp only [pick,beq_iff_eq,ite_eq_right hk,ite_true,ends,chord]
      exact ⟨List.Perm.swap _ _ _,by rw [metric_swap]⟩
    obtain ⟨hp,he⟩ := ih (by simpa [ends,hk,hl] using h)
    obtain ⟨b,U,e⟩ : ∃ b U, pick a T = (b,U) := ⟨_,_,rfl⟩
    simp only [pick,beq_iff_eq,ite_eq_right hk,ite_eq_right hl,ends,chord,e] at hp he ⊢
    refine ⟨?_, by rw [he, mul_left_comm]⟩
    refine ((hp.cons l).cons k).trans ?_
    exact (List.perm_append_comm (l₁:=[k,l]) (l₂:=[a,b])).append_right (ends U)

end Bilayer.Triplet.Cluster.Diagram.Loops
