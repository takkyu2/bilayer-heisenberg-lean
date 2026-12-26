module

public import Bilayer.Triad.Series

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate
open scoped BigOperators
namespace Bilayer.Dynamic.Triad
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

variable {u : Wave (box n g)}
variable {w k b : ℕ} {x y : Column} {l : Columns}
variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
variable (h : k*(2^w)^2 < 2^b)
include hn hg hu h

theorem line_val (hx : valid x.1) (hy : valid y.1) :
    Lin.val u (line w k b x y) = ∑ i ∈ range k, form (term u w i x) (term u w i y) := by
  rw [line,Lin.val_mul,entry_val hn hg hu hx hy,packed_eq u h]

theorem cross_val (hx : valid x.1) (hl : checked l = true) :
    Lin.val u (cross w k b x l) = ∑ i ∈ range k, form (term u w i x) (series u w i l) := by
  induction l with
  | nil => simp [cross,series]
  | cons y l ih =>
    obtain ⟨hy,ht⟩ := checked_cons.mp hl
    rw [cross,List.flatMap_cons,← cross,Lin.val_append,line_val hn hg hu h hx hy,ih ht]
    simp only [series,distribute,Finset.sum_add_distrib]

theorem square_val (hl : checked l = true) :
    Lin.val u (square w k b l) = ∑ i ∈ range k, form (series u w i l) (series u w i l) := by
  induction l with
  | nil => simp [square,series]
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := checked_cons.mp hl
    rw [square,Lin.val_append,Lin.val_append,Lin.val_mul,
      cross_val hn hg hu h hx ht,line_val hn hg hu h hx hx,ih ht,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [series,distribute,distribute_left,distribute_left,swap (series u w i l) (term u w i x)]
    norm_num
    ring

theorem square_nonneg (hl : checked l = true) : 0 ≤ Lin.val u (square w k b l) := by
  rw [square_val hn hg hu h hl]
  exact Finset.sum_nonneg fun i _ => pos _

end Bilayer.Dynamic.Triad
