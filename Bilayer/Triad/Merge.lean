module

public import Bilayer.Triad.Portion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order

variable {n w k b : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! Merge summaries, with no ordering or uniqueness hypothesis on the inputs.
Ordering is used only to make the following exact compaction inexpensive. -/

def weave : ℕ → Lin → Lin → Lin
  | 0, a, d => a ++ d
  | _+1, [], d => d
  | _+1, a, [] => a
  | m+1, a::l, d::r =>
    if Nat.ble a.1 d.1 then a :: weave m l (d::r)
    else d :: weave m (a::l) r

theorem weave_val (m : ℕ) (a d : Lin) :
    Lin.val u (weave m a d) = Lin.val u a + Lin.val u d := by
  induction m generalizing a d with
  | zero => rw [weave,Lin.val_append]
  | succ m ih =>
    cases a with
    | nil => simp [weave]
    | cons a l =>
      cases d with
      | nil => simp [weave]
      | cons d r =>
        rw [weave]
        split <;> rw [Lin.val_cons,ih] <;> simp only [Lin.val_cons] <;> abel

def pooled : List Lin → Lin
  | [] => []
  | a::l =>
    let r := pooled l
    Lin.compact (weave (a.length+r.length) a r)

theorem pooled_val (s : List Lin) : Lin.val u (pooled s) = Lin.val u s.flatten := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    simp only [pooled,Lin.val_compact,weave_val,ih,List.flatten_cons,Lin.val_append]

theorem joined_blocks {l : Columns} {s : List Lin} {t : Lin}
    (hw : k*(2^w)^2 < 2^b) (hl : checked l = true) (hc : Checked w k b l s.flatten)
    (hcalc : pooled s = t) : Flips.Valid t := by
  intro n g u hn hg hu
  rw [← hcalc,pooled_val,hc.value]
  exact square_nonneg hn hg hu hw hl

end Bilayer.Dynamic.Triad
