module

public import Bilayer.Triad.Extend
public import Bilayer.Diagram.Collect

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open Signal

/-! The terms of a triangular sum can be checked in blocks without
declaring independent square roots for different blocks. Interactions
between consecutive blocks are included by keeping the full tail. -/

variable {w k b : ℕ} {u : Wave (box n g)}

def summarize (r : Lin) : Lin :=
  Lin.compact (Triplet.Cluster.Diagram.arrange Prod.fst 40 r)

theorem summarize_val (r : Lin) : Lin.val u (summarize r) = Lin.val u r := by
  rw [summarize,Lin.val_compact]
  exact ((Triplet.Cluster.Diagram.arrange_perm _ _ r).map _).sum_eq

def portion (w k b : ℕ) (rest : Columns) : Columns → Lin
  | [] => []
  | a::l => line w k b a a ++ Lin.mul 2 (cross w k b a (l++rest)) ++ portion w k b rest l

theorem square_append (a d : Columns) :
    square w k b (a++d) = portion w k b d a ++ square w k b d := by
  induction a with
  | nil => rfl
  | cons x a ih => rw [List.cons_append,square,ih,portion,List.append_assoc _ (portion ..)]

inductive Checked (w k b : ℕ) : Columns → Lin → Prop
  | nil : Checked w k b [] []
  | cons {d : Columns} {r t : Lin} (a : Columns)
      (h : summarize (portion w k b d a) = r) (hu : Checked w k b d t) :
      Checked w k b (a++d) (r++t)

theorem Checked.value {a : Columns} {r : Lin} (h : Checked w k b a r) :
    Lin.val u r = Lin.val u (square w k b a) := by
  induction h with
  | nil => rfl
  | cons a h _ ih =>
    rw [square_append,Lin.val_append,Lin.val_append,ih,← h,summarize_val]

theorem grouped {l : Columns} {r t : Lin}
    (hw : k*(2^w)^2 < 2^b) (hl : checked l = true) (hc : Checked w k b l r)
    (hcalc : summarize r = t) : Flips.Valid t := by
  intro n g u hn hg hu
  rw [← hcalc,summarize_val,hc.value]
  exact square_nonneg hn hg hu hw hl

end Bilayer.Dynamic.Triad
