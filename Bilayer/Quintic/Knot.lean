module

public import Bilayer.Quintic.Totals
public import Bilayer.Fourth.Row
public import Bilayer.Signal.Expanded
public import Bilayer.Signal.Knot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Combining the four measured frequency orders -/

def bill (q : Weights) (e : ℤ) :=
  Lin.compact (Lin.diff (Height.expanded q) (Lin.mul e Fourth.fourthRow))

theorem bill_val {q : Weights} {e : ℤ} {u : Wave (box n g)}
    (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) (h : fits q) :
    Lin.val u (bill q e) = 𝔼 p, density q e u p := by
  rw [bill,Lin.val_compact,Lin.val_diff,← Height.expanded_eq,moments_val hn hg hu h,
    Lin.val_mul,Fourth.row_four hn hg hu]
  change _ = 𝔼 p, (value q u p - 96*(e:ℝ)*Dynamic.spectrum u p 4)
  rw [expect_sub_distrib,← mul_expect]
  ring

theorem certify {p : Price} {q : Weights} {s : Totals} {m y : Lin} {a e : ℤ}
    (ha : 0 ≤ a) (hk : 0 < massAt q.w) (hf : fits q) (hs : s.check p)
    (hp : Upper p q e) (hn : Lower p q e) (hm : bill q e = m) (hy : Positive y) :
    (point p q s m y a).Holds := by
  subst m
  refine ⟨show 0 < 24*massAt q.w by positivity,show 0 ≤ 24*a by positivity,?_⟩
  intro g r hg hr h
  change (p.ref:ℝ) ≤ 1000*(r*g) at h
  have he := sum_bound hs hp hn hg hr (by rw [Price.ratio]; linarith)
  filter_upwards [he,large_side 12] with n he hl
  intro u hu
  have hb := binding_corr (by unfold side at hl; omega) hg hu
  have hl' := hy hl hu.1
  have hu' := he u hu
  rw [← bill_val (e:=e) hl hg hu hf] at hu'
  simp only [point,Signal.residue,Lin.val_compact,Lin.val_append,Lin.val_mul,Lin.val_diff,Lin.val_c,
    Lin.val_shift,obs_plane hl hg hu,obs_rung hl hg hu,hb]
  push_cast
  linarith only [hu',hl']

end Bilayer.Quintic
