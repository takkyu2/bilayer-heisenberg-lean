module

public import Bilayer.Blend.Split

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

/-! # Pairings with any number of external sites -/

def ends : Pairs → List ℕ
  | [] => []
  | (a,b)::T => a::b::ends T

def chord (f : ℕ → R) : Pairs → Poly R
  | [] => 1
  | (a,b)::T => metric (f a) (f b) * chord f T

def clearOf (f : ℕ → R) (T : Pairs) :=
  ((ends T).map f).Nodup

theorem placed (f : ℕ → R) (T : Pairs) :
    Lies ((ends T).map f).toFinset (chord f T) := by
  induction T with
  | nil => simpa [chord, ends] using (lies_ket (0 : Key R))
  | cons p T ih =>
    obtain ⟨a,b⟩ := p
    simpa [ends,chord] using (lies_metric (f a) (f b)).mul ih

theorem apart_of_ne {f : ℕ → R} {T : Pairs} (h : chord f T ≠ 0) :
    clearOf f T := by
  induction T with
  | nil => simp [clearOf,ends]
  | cons p T ih =>
    obtain ⟨a,b⟩ := p
    rw [chord] at h
    have hab : f a ≠ f b := by
      intro e
      rw [e,metric_zero,zero_mul] at h
      contradiction
    have ho : Disjoint ({f a,f b} : Finset R) ((ends T).map f).toFinset :=
      by_contra fun e => h ((lies_metric _ _).mul_zero (placed _ _) e)
    simp only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left,List.mem_toFinset] at ho
    have hi := ih (fun e => h (by rw [e,mul_zero]))
    simp only [clearOf,ends,List.map_cons,List.nodup_cons,List.mem_cons] at *
    exact ⟨not_or.mpr ⟨hab,ho.1⟩,ho.2,hi⟩

theorem clear_tail {f : ℕ → R} {T : Pairs} (h : i ∉ (ends T).map f) :
    Clear i (chord f T) :=
  (placed _ _).clear (by simpa using h)

end Bilayer.Triplet.Cluster.Diagram.Loops
