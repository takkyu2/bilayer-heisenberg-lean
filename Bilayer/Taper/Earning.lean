module

public import Bilayer.Taper.Credit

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

theorem earned {C : Taper.Cover} {j l : ℤ} {p : Price} {q w : Weights} {s v : Totals} {c : Shift}
    {m y : Lin} {a e d : ℤ} (hC : Taper.reversePrice C p c j l)
    {k : ℤ} (hx : 0 ≤ (Angular.combine s v).extra) (hk₀ : 0 ≤ k)
    (hpay : 2*k*p.ref^2 ≤ -1000*(j+l))
    (ha : 0 ≤ a) (hk : 0 < massAt q.w)
    (hf : fitsMain q) (hw : fitsTilt w) (hs : s.check p) (hv : check v c)
    (hp : Quintic.Upper p q e) (hn : Quintic.Lower p q e)
    (hp' : ∀ b, Sharp.Upper b (Sharp.endpoint b p c) (Sharp.lifted b q w) e)
    (hn' : ∀ b, Sharp.Lower b (Sharp.endpoint b p c) (Sharp.lifted b q w) e)
    (hm : account q w e d = m) (hy : Positive y) :
    (point p q (Angular.combine s v) (m ++ Taper.bonus p.ref k) y a).Holds := by
  subst m
  refine ⟨show 0 < 24*massAt q.w by positivity,show 0 ≤ 24*a by positivity,?_⟩
  intro g r hg hr h
  change (p.ref:ℝ) ≤ 1000*(r*g) at h
  have he := Taper.with_interest hC hs hv hp hn hp' hn' hx hk₀ hpay hg hr (by rw [Price.ratio]; linarith)
  filter_upwards [he,large_side 26] with n he hl
  intro u hu
  have hb := binding_corr (by unfold side at hl; omega) hg hu
  have hh : 12 < side n := by omega
  have hl' := hy hh hu.1
  have hu' := he u hu
  rw [← account_val hl hg hu hf hw (e:=e) (d:=d)] at hu'
  simp only [point,Signal.residue,Lin.val_compact,Lin.val_append,Lin.val_mul,Lin.val_diff,Lin.val_c,
    Lin.val_shift,Taper.bonus_val,obs_plane hh hg hu,obs_rung hh hg hu,hb]
  push_cast
  linarith only [hu',hl']

end Bilayer.Reach
