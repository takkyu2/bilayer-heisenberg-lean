module

public import Bilayer.Reach.Bands

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

open Angular

def omitThird (q : Weights) := {q with b := []}
def fitsMain (q : Weights) := fits (omitThird q) ∧ q.b.length ≤ 13
def fitsTilt (w : Weights) := short (omitThird w) ∧ w.b.length ≤ 11
instance (q : Weights) : Decidable (fitsMain q) := by unfold fitsMain; infer_instance
instance (w : Weights) : Decidable (fitsTilt w) := by unfold fitsTilt; infer_instance

def account (q w : Weights) (e d : ℤ) :=
  Lin.compact (Lin.diff (Angular.account (omitThird q) (omitThird w) e d)
    (combineRows Plain.cached 0 q.b ++ combineRows Tilt.cached 0 w.b))

theorem account_val {q w : Weights} {e d : ℤ} (hn : 26 < side n) (hg : 0 ≤ g)
    (hu : Ground (box n g) u) (hf : fitsMain q) (hw : fitsTilt w) :
    Lin.val u (account q w e d) = 𝔼 p, Angular.density q w e u p := by
  rw [account,Lin.val_compact,Lin.val_diff,Lin.val_append,
    Angular.account_val (show 12 < side n by omega) hg hu hf.1 hw.1,
    plain_val hn hg hu _ _ (by simpa using hf.2),tilt_val hn hg hu _ _ (by simpa using hw.2),
    ← expect_add_distrib,← expect_sub_distrib]
  refine expect_congr rfl fun p _ => ?_
  simp only [Angular.density,Quintic.density,Signal.value,omitThird,amplitude,pow_zero]
  ring

theorem accepted {p : Price} {q w : Weights} {s v : Totals} {c : Shift}
    {m y : Lin} {a e d : ℤ} (ha : 0 ≤ a) (hk : 0 < massAt q.w)
    (hf : fitsMain q) (hw : fitsTilt w) (hs : s.check p) (hv : check v c)
    (hp : Quintic.Upper p q e) (hn : Quintic.Lower p q e)
    (hp' : Quintic.Upper (endpoint p c) (lifted q w) e)
    (hn' : Quintic.Lower (endpoint p c) (lifted q w) e)
    (hm : account q w e d = m) (hy : Positive y) :
    (point p q (Angular.combine s v) m y a).Holds := by
  subst m
  refine ⟨show 0 < 24*massAt q.w by positivity,show 0 ≤ 24*a by positivity,?_⟩
  intro g r hg hr h
  change (p.ref:ℝ) ≤ 1000*(r*g) at h
  have he := sum_bound hs hv hp hn hp' hn' hg hr (by rw [Price.ratio]; linarith)
  filter_upwards [he,large_side 26] with n he hl
  intro u hu
  have hb := binding_corr (by unfold side at hl; omega) hg hu
  have hh : 12 < side n := by omega
  have hl' := hy hh hu.1
  have hu' := he u hu
  rw [← account_val hl hg hu hf hw (e:=e) (d:=d)] at hu'
  simp only [point,Signal.residue,Lin.val_compact,Lin.val_append,Lin.val_mul,Lin.val_diff,Lin.val_c,
    Lin.val_shift,obs_plane hh hg hu,obs_rung hh hg hu,hb]
  push_cast
  linarith only [hu',hl']

end Bilayer.Reach
