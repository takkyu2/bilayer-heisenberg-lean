module

public import Bilayer.Triad.Merge

/-! Contiguous sections of the upper triangle. A section starts at a literal
suffix of the original column list and ends just before another suffix.
Cross terms use every column strictly to the right, including later sections.
Only checked summaries are compacted between independent proof modules. -/

@[expose] public section
noncomputable section
namespace Bilayer.Dynamic.Triad

variable {n w k b : ℕ} {g : ℝ} {u : Wave (box n g)}

inductive Runs (w k b : ℕ) : Columns → Columns → Lin → Prop
  | nil {a : Columns} : Runs w k b a a []
  | row {d l : Columns} {r t : Lin} (a : Columns)
      (h : summarize (portion w k b d a) = r)
      (hr : Runs w k b d l t) : Runs w k b (a++d) l (r++t)
  | join {a d l : Columns} {r t : Lin}
      (h : Runs w k b a d r) (hr : Runs w k b d l t) : Runs w k b a l (r++t)
  | collect {a d : Columns} {t : Lin} (r : List Lin)
      (h : Runs w k b a d r.flatten) (he : pooled r = t) : Runs w k b a d t

theorem Runs.value {a d : Columns} {r : Lin} (h : Runs w k b a d r) :
    Lin.val u (square w k b a) = Lin.val u r + Lin.val u (square w k b d) := by
  induction h with
  | nil => rw [Lin.val_nil, zero_add]
  | row a h _ ih =>
    rw [square_append, Lin.val_append, ih, Lin.val_append, ← h, summarize_val, add_assoc]
  | join _ _ h k => rw [h, k, Lin.val_append, add_assoc]
  | collect _ _ he ih => rw [← he, pooled_val, ih]

theorem Runs.valid {l : Columns} {r : Lin}
    (h : Runs w k b l [] r) (hw : k*(2^w)^2 < 2^b) (hl : checked l = true) :
    Flips.Valid r := by
  intro n g u hn hg hu
  have hp := square_nonneg hn hg hu hw hl
  rwa [h.value, square, Lin.val_nil, add_zero] at hp

end Bilayer.Dynamic.Triad
