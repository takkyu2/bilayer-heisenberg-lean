module

public import Bilayer.Slices.Bands

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {a b : Item} {V W X Y Z : Plan} {L : Records}

/-! # Each one of the signs in a mask sends a whole product to just one sum -/

def votes (b : ℕ) : ℕ → Plan → Plan
  | _, [] => []
  | q, a::V => if Nat.beq (q%2) b then a :: votes b (q/2) V else votes b (q/2) V

def cap (m : ℕ) (V : Plan) := V.filter fun a => Nat.ble a.deg m
def retain (m q : ℕ) (V : Plan) := votes 1 q (cap m V)
def reject (m q : ℕ) (V : Plan) := votes 0 q (cap m V) ++ later m V

theorem eval_votes (q : ℕ) (V : Plan) (n : ℕ) (z t : ℝ) :
    interpret n z t (votes 1 q V) + interpret n z t (votes 0 q V) = interpret n z t V := by
  induction V generalizing q with
  | nil => simp [votes]
  | cons a V ih =>
    rcases show q%2 = 0 ∨ q%2 = 1 by omega with h|h <;>
      simp only [votes,h,Nat.beq_eq,zero_ne_one,one_ne_zero,ite_false,ite_true,calc_cons']
    · rw [add_left_comm,ih]
    rw [add_assoc,ih]

theorem eval_cap (m : ℕ) (V : Plan) (n : ℕ) (z t : ℝ) :
    interpret n z t (cap m V) + interpret n z t (later m V) = interpret n z t V := by
  induction V with
  | nil => simp [cap,later]
  | cons a V ih =>
    rw [cap,later,List.filter_cons,List.filter_cons]
    simp only [Nat.ble_eq]
    by_cases h : a.deg ≤ m
    · rw [ite_eq_left h,ite_eq_right (by omega),calc_cons',add_assoc,← cap,← later,ih,calc_cons']
    rw [ite_eq_right h,ite_eq_left (by omega),calc_cons',add_left_comm,← cap,← later,ih,calc_cons']

theorem eval_retain (m q : ℕ) (V : Plan) (n : ℕ) (z t : ℝ) :
    interpret n z t (retain m q V) + interpret n z t (reject m q V) = interpret n z t V := by
  rw [retain,reject,calc_join,← add_assoc,eval_votes,eval_cap]

theorem votes_mem {b q : ℕ} (h : a ∈ votes b q V) : a ∈ V := by
  induction V generalizing q with
  | nil => simp [votes] at h
  | cons e V ih =>
    rw [votes] at h
    split at h
    · exact List.mem_cons.mpr ((List.mem_cons.mp h).imp_right ih)
    exact List.mem_cons_of_mem _ (ih h)

theorem paid_retain (h : Paid s n z t V) (m q : ℕ) : Paid s n z t (retain m q V) :=
  fun a ha => h a (List.mem_filter.mp (votes_mem ha)).1

theorem paid_reject (h : Paid s n z t V) (m q : ℕ) : Paid s n z t (reject m q V) := by
  intro a ha
  rcases List.mem_append.mp ha with h₁|h₂
  · exact h a (List.mem_filter.mp (votes_mem h₁)).1
  exact h a (List.mem_filter.mp h₂).1

end Bilayer.Triplet.Cluster.Diagram.Slices
