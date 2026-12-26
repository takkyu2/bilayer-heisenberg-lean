module

public import Bilayer.Flips.Line
public import Bilayer.Signal.Knot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Flips
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}
variable {i j k l : Site P} {u : Wave P} {z : ℂ}


open Signal

/-- Allow ground-state-only tests in addition to the unconditional Gram part. -/
def Valid (r : Lin) : Prop :=
  ∀ {n : ℕ} {g : ℝ} {v : Wave (box n g)}, 12 < side n →
    0 ≤ g → Ground (box n g) v → 0 ≤ Lin.val v r

theorem extend {p : Price} {q : Weights} {s : Totals} {m y z : Lin} {a : ℤ}
    (h : (point p q s m y a).Holds) (hz : Valid z) :
    (point p q s m (Lin.compact (y ++ z)) a).Holds := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro g r hg hr hgr
  filter_upwards [h.2.2 g r hg hr hgr, large_side 12] with n he hl
  intro v hv
  have eq := he v hv
  simp only [point, Signal.residue, Lin.val_compact, Lin.val_append, Lin.val_mul,
    Lin.val_diff, Int.cast_ofNat] at eq ⊢
  linarith only [eq, hz hl hg hv]

theorem add_sums {p : Price} {q : Weights} {s : Totals} {m y z : Lin} {a : ℤ}
    (rs : List (Rule × ℕ)) (h : (point p q s m y a).Holds)
    (hcalc : Lin.compact (y ++ sums rs) = z) : (point p q s m z a).Holds := by
  rw [← hcalc]
  exact extend h (fun hn hg hv => sums_nonneg hn hg hv rs)

end Bilayer.Dynamic.Flips
