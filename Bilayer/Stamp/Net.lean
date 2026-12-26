module

public import Bilayer.Overlap.Merge
public import Bilayer.Marker.Window

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

def net (α : Cell → R) (z : ℝ) (w : Pairs) := weave z α (Compact.decode w)

theorem net_cons (α : Cell → R) (z : ℝ) (p : ℕ × ℕ) (w : Pairs) :
    net α z (p::w) = cord z (α (pt p.1)) (α (pt p.2)) * net α z w := rfl

theorem net_append (α : Cell → R) (z : ℝ) (w v : Pairs) :
    net α z (w++v) = net α z w * net α z v := by
  rw [net,decode_append,weave_append]
  rfl

theorem net_put (α : Cell → R) (z : ℝ) (p : ℕ × ℕ) (w : Pairs) :
    net α z (put p w) = net α z (p::w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [put]
    split
    · rfl
    rw [net_cons,ih,net_cons,net_cons,net_cons,mul_left_comm]

theorem net_normPairs (α : Cell → R) (z : ℝ) (w : Pairs) :
    net α z (normPairs w) = net α z w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [normPairs,net_put,net_cons,net_cons,ih,orient]
    split
    · rfl
    rw [Prod.fst_swap,Prod.snd_swap,cord_swap]


def amountAt (α : Cell → R) (z : ℝ) (T : Rows) :=
  (T.map fun e => (e.1:ℂ) • net α z e.2).sum

theorem amountAt_cons (α : Cell → R) (z : ℝ) (e : Row) (T : Rows) :
    amountAt α z (e::T) = (e.1:ℂ) • net α z e.2 + amountAt α z T := rfl

theorem amountAt_push (α : Cell → R) (z : ℝ) (T : Rows) (e : Row) :
    amountAt α z (push T e) = (e.1:ℂ) • net α z e.2 + amountAt α z T := by
  cases T with
  | nil => rfl
  | cons f U =>
    rw [push]
    split
    next h => rw [amountAt_cons,amountAt_cons,Int.cast_add,add_smul,(same_iff ..).mp h,add_assoc]
    rfl

theorem amountAt_fold (α : Cell → R) (z : ℝ) (T U : Rows) :
    amountAt α z (T.foldl push U) = amountAt α z T + amountAt α z U := by
  induction T generalizing U with
  | nil => simp [amountAt]
  | cons e T ih =>
    rw [List.foldl_cons,ih,amountAt_push,amountAt_cons]; abel

theorem amountAt_group (α : Cell → R) (z : ℝ) (T : Rows) :
    amountAt α z (group T) = amountAt α z T := by
  have hz (U : Rows) : amountAt α z (U.filter fun e => decide (e.1 ≠ 0)) = amountAt α z U := by
    induction U with
    | nil => rfl
    | cons e U ih =>
      rw [List.filter_cons,amountAt_cons]
      split
      · rw [amountAt_cons,ih]
      next h => simp only [decide_eq_true_eq,not_not] at h; rw [ih,h]; simp
  rw [group,hz,amountAt_fold,show amountAt α z [] = 0 from rfl,add_zero]
  exact ((rank_perm T).map fun e => (e.1:ℂ) • net α z e.2).sum_eq

theorem amountAt_gathered (α : Cell → R) (z : ℝ) (T : Rows) :
    amountAt α z (gathered T) = amountAt α z T := by
  rw [gathered,amountAt_group]
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [List.filter_cons,amountAt_cons]
    split
    · rw [List.map_cons,amountAt_cons,ih,net_normPairs]
    next h =>
      rw [ih,net,weave_zero z _ (mt (distinct_net _).mpr h),smul_zero,zero_add]

end Bilayer.Triplet.Cluster.Stamp
