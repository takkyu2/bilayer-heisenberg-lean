module

public import Bilayer.Compact.Rows

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

/-! # Gathering equal compact words

Ordering keys are used only for the permutation. A full equality
test on the pairs is required when combining two coefficients.
-/

def stamp (w : Pairs) := w.foldl (fun a p => a*16777216 + key p) 1
def rank (T : Rows) : Rows :=
  (arrange Prod.fst 72 (T.map fun e => ((stamp e.2 * 2654435761) % 4294967291,e))).map Prod.snd

def samePairs : Pairs → Pairs → Bool
  | [],[] => true
  | p::w,q::v => Nat.beq p.1 q.1 && Nat.beq p.2 q.2 && samePairs w v
  | _,_ => false

def push (T : Rows) (e : Row) : Rows :=
  match T with
  | [] => [e]
  | f::U => if samePairs e.2 f.2 then (e.1+f.1,e.2)::U else e::f::U

def group (T : Rows) := ((rank T).foldl push []).filter fun e => decide (e.1 ≠ 0)

theorem same_iff (w v : Pairs) : samePairs w v ↔ w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp [samePairs]
  | cons p w ih =>
    cases v with
    | nil => simp [samePairs]
    | cons q v => simp [samePairs,Nat.beq_eq,ih,Prod.ext_iff]

theorem rank_perm (T : Rows) : (rank T).Perm T := by
  unfold rank
  refine (List.Perm.map _ (arrange_perm _ _ _)).trans ?_
  simp [comp_def]

def value (n : ℕ) (z : ℝ) (T : Rows) := read n z (table T)

theorem value_cons (n : ℕ) (z : ℝ) (e : Row) (T : Rows) :
    value n z (e::T) = (e.1:ℂ) • localVal n z e.2 + value n z T := rfl

theorem value_push (n : ℕ) (z : ℝ) (T : Rows) (e : Row) :
    value n z (push T e) = (e.1:ℂ) • localVal n z e.2 + value n z T := by
  cases T with
  | nil => rfl
  | cons f U =>
    rw [push]
    split
    next h => rw [value_cons,value_cons,Int.cast_add,add_smul,(same_iff ..).mp h,add_assoc]
    rfl

theorem value_fold (n : ℕ) (z : ℝ) (T U : Rows) :
    value n z (T.foldl push U) = value n z T + value n z U := by
  induction T generalizing U with
  | nil => simp [value,table]
  | cons e T ih =>
    rw [List.foldl_cons,ih,value_push,value_cons]; abel

theorem value_group (n : ℕ) (z : ℝ) (T : Rows) :
    value n z (group T) = value n z T := by
  have hz (U : Rows) : value n z (U.filter fun e => decide (e.1 ≠ 0)) = value n z U := by
    induction U with
    | nil => rfl
    | cons e U ih =>
      rw [List.filter_cons,value_cons]
      split
      · rw [value_cons,ih]
      next h => simp only [decide_eq_true_eq,not_not] at h; rw [ih,h]; simp
  rw [group,hz,value_fold,show value n z [] = 0 from rfl,add_zero]
  exact (((rank_perm T).map castRow).map fun e => (e.1:ℂ) • localNet n z e.2).sum_eq

def gathered (T : Rows) :=
  group ((T.filter fun e => distinct (sites e.2)).map fun e => (e.1,normPairs e.2))

theorem value_gathered (n : ℕ) (z : ℝ) (T : Rows) :
    value n z (gathered T) = value n z T := by
  rw [gathered,value_group]
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [List.filter_cons,value_cons]
    split
    · rw [List.map_cons,value_cons,ih,val_normPairs]
    next h =>
      rw [ih,localVal,localNet,weave_zero z _ (mt (distinct_net _).mpr h),smul_zero,zero_add]

end Bilayer.Triplet.Cluster.Diagram.Compact
