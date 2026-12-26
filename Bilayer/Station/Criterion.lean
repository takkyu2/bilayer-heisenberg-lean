module

public import Bilayer.Station.Rung
public import Bilayer.Station.Lift
public import Bilayer.Quintic.Knot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Station
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel
open scoped BigOperators
variable {P : Period} {n : ℕ} {g : ℝ}
variable {u : Wave (box n g)} {i j k l : Addr}

open Cert Signal Quintic

/-! # Incorporating a multiple of a stationary observable into a momentum estimate -/

def account (q : Weights) (e d : ℤ) :=
  Lin.compact (Lin.diff (expanded q) (Lin.mul e Fourth.fourthRow) ++ Lin.mul d constraint)

theorem account_val {q : Weights} {e d : ℤ}
    (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) (h : fits q) :
    Lin.val u (account q e d) = 𝔼 p, Quintic.density q e u p := by
  rw [account,Lin.val_compact,Lin.val_append,Lin.val_mul,constraint_zero hn hg hu,
    mul_zero,add_zero,← expanded_eq,Height.expanded_eq,← Lin.val_compact]
  exact bill_val hn hg hu h

theorem accepted {p : Price} {q : Weights} {s : Totals} {m y : Lin} {a e d : ℤ}
    (ha : 0 ≤ a) (hk : 0 < massAt q.w) (hf : fits q) (hs : s.check p)
    (hp : Upper p q e) (hn : Lower p q e) (hm : account q e d = m) (hy : Positive y) :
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
  rw [← account_val (e:=e) (d:=d) hl hg hu hf] at hu'
  simp only [point,Signal.residue,Lin.val_compact,Lin.val_append,Lin.val_mul,Lin.val_diff,Lin.val_c,
    Lin.val_shift,obs_plane hl hg hu,obs_rung hl hg hu,hb]
  push_cast
  linarith only [hu',hl']

end Bilayer.Station
