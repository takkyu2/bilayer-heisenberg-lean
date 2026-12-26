module

public import Bilayer.Seventh.Preserve.Whole
public import Bilayer.Seventh.Preserve.Vote

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

/-! A larger degree cutoff can insert extra bits at arbitrary positions.
Compare votes after skipping the degrees invisible to the smaller mask. -/

def aligned (j : ℕ) : ℕ → ℕ → Plan → Bool
  | _, _, [] => true
  | p, q, a::A =>
    if Nat.ble a.deg j then
      Nat.beq (p%2) (q%2) && aligned j (p/2) (q/2) A
    else aligned j (p/2) q A

theorem aligned_votes {p q : ℕ} (h : aligned j p q A = true) :
    Agree j (votes 1 p A) (votes 1 q (cap j A)) := by
  induction A generalizing p q with
  | nil => rfl
  | cons a A ih =>
    have e : cap j (a::A) = if Nat.ble a.deg j then a :: cap j A else cap j A :=
      List.filter_cons
    rw [votes, e]
    rw [aligned] at h
    split at h
    next ha =>
      rw [ite_eq_left ha,votes]
      simp only [Bool.and_eq_true,Nat.beq_eq] at h
      specialize ih h.2
      rw [h.1]
      split
      · exact (self j [a]).append ih
      · exact ih
    next ha =>
      rw [ite_eq_right ha]
      specialize ih h
      split
      · unfold Agree cap at ih ⊢
        rw [List.filter_cons,ite_eq_right ha,ih]
      · exact ih

theorem aligned_retain {p q : ℕ} (hj : j ≤ m)
    (h : aligned j p q (cap m A) = true) :
    Agree j (retain m p A) (retain j q A) := by
  have ht := aligned_votes h
  have he : cap j (cap m A) = cap j A := by
    unfold cap
    rw [List.filter_filter]
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.ble_eq]
    omega
  rw [he] at ht
  exact ht

theorem aligned_panels {L : Records} (h : Agree j A B) (hk : k ≤ j) :
    (panels L A k).flatten = (panels L B k).flatten := by
  simp only [panels_eq sampleRate,Compact.low,select_realize,h.rows hk]

end Bilayer.Triplet.Cluster.Diagram.Preserve
