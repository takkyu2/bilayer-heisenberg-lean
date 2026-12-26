module

public import Bilayer.Triad.Positive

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

theorem add_square {p : Price} {q : Weights} {s : Totals} {m y z : Lin} {a : ℤ}
    (w k b : ℕ) (l : Columns)
    (h : (point p q s m y a).Holds)
    (hw : k*(2^w)^2 < 2^b)
    (hl : checked l = true)
    (hcalc : Lin.compact (y ++ square w k b l) = z) :
    (point p q s m z a).Holds := by
  rw [← hcalc]
  exact Flips.extend h (fun hn hg hu => square_nonneg hn hg hu hw hl)

theorem add_compressed {p : Price} {q : Weights} {s : Totals} {m y z r : Lin} {a : ℤ}
    (h : (point p q s m y a).Holds)
    (hr : Flips.Valid r)
    (hcalc : Lin.compact (y ++ r) = z) :
    (point p q s m z a).Holds := by
  rw [← hcalc]
  exact Flips.extend h hr

theorem compressed {w k b : ℕ} {l : Columns} {r : Lin}
    (hw : k*(2^w)^2 < 2^b) (hl : checked l = true)
    (hcalc : Lin.compact (square w k b l) = r) : Flips.Valid r := by
  intro n g u hn hg hu
  rw [← hcalc,Lin.val_compact]
  exact square_nonneg hn hg hu hw hl

end Bilayer.Dynamic.Triad
