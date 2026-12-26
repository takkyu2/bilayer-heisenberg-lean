module

public import Bilayer.Seventh.Preserve.Filter

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

/-! On a masked sum, look only at degrees and at the decisions
of the mask on degrees up to j. -/

def keeps (j : ℕ) : ℕ → Plan → Bool
  | _, [] => true
  | q, a::A =>
    (if Nat.ble a.deg j then Nat.beq (q%2) 1 else true) && keeps j (q/2) A

theorem vote_agree {q : ℕ} (h : keeps j q A = true) : Agree j (votes 1 q A) A := by
  induction A generalizing q with
  | nil => rfl
  | cons a A ih =>
    simp only [keeps,Bool.and_eq_true] at h
    specialize ih h.2
    rw [votes]
    split
    · exact (self j [a]).append ih
    next he =>
      have hn : ¬ Nat.ble a.deg j := by
        intro hh
        exact he ((ite_eq_left hh).symm.trans h.1)
      unfold Agree cap at *
      rw [List.filter_cons,ite_eq_right hn,ih]

theorem retain_agree {q : ℕ} (hj : j ≤ m)
    (h : keeps j q (cap m A) = true) : Agree j (retain m q A) A := by
  have ht := vote_agree h
  have he : cap j (cap m A) = cap j A := by
    unfold cap
    rw [List.filter_filter]
    congr 1
    funext a
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,Nat.ble_eq]
    omega
  exact Eq.trans ht he

end Bilayer.Triplet.Cluster.Diagram.Preserve
