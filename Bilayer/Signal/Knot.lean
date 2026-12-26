module

public import Bilayer.Signal.Bonds
public import Bilayer.Block.Eight

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A single bound, valid at any nonnegative coupling paying the rate -/

open Block.Exchange

structure Knot where
  ref : ℤ
  gain : ℤ
  h : ℤ
  cost : ℤ
  extra : ℤ
  residual : Lin

def residue (m y : Lin) (s : Totals) (a : ℤ) : Lin :=
  Lin.compact (Lin.mul 24 (Lin.diff m y) ++ Lin.c 27 (2*s.plane+12*a) ++
    Lin.shift (Lin.c 3 (2*s.u+3*a)))

def point (p : Price) (q : Weights) (s : Totals) (m y : Lin) (a : ℤ) : Knot :=
  ⟨p.ref,24*massAt q.w,24*a,12*s.fixed,12*s.extra,residue m y s a⟩

def Positive (y : Lin) : Prop :=
  ∀ {n : ℕ} {g : ℝ} {u : Wave (box n g)}, 12 < side n → mass u = 1 → 0 ≤ Lin.val u y

theorem pair {c d : List ℤ} {f k : ℕ → Block.Factor}
    (hc : Valid c f) (hd : Valid d k) : Positive (pairOf c d) :=
  fun hn hu => pair_nonneg hc hd hn hu

def Knot.Holds (A : Knot) : Prop :=
  0 < A.gain ∧ 0 ≤ A.h ∧ ∀ g r : ℝ, 0 ≤ g → 1 ≤ r → (A.ref:ℝ) ≤ 1000*(r*g) →
    ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
    Lin.val u A.residual + A.h*binding u - A.cost - r*A.extra ≤ A.gain*peak u

theorem point_holds {p : Price} {q : Weights} {s : Totals} {m y : Lin} {a : ℤ}
    (ha : 0 ≤ a) (hk : 0 < massAt q.w) (hf : fits q) (hs : s.check p)
    (hp : p.Upper q) (hn : p.Lower q) (hm : moments q = m) (hy : Positive y) :
    (point p q s m y a).Holds := by
  subst m
  refine ⟨show 0 < 24*massAt q.w by positivity,show 0 ≤ 24*a by positivity,?_⟩
  intro g r hg hr h
  change (p.ref:ℝ) ≤ 1000*(r*g) at h
  have he := Totals.sum_bound hs hp hn hg hr (by rw [Price.ratio]; linarith)
  filter_upwards [he,large_side 12] with n he hl
  intro u hu
  have hb := binding_corr (by unfold side at hl; omega) hg hu
  have hl' := hy hl hu.1
  have hu' := he u hu
  rw [← moments_val hl hg hu hf] at hu'
  simp only [point,residue,Lin.val_compact,Lin.val_append,Lin.val_mul,Lin.val_diff,Lin.val_c,
    Lin.val_shift,obs_plane hl hg hu,obs_rung hl hg hu,hb]
  push_cast
  linarith only [hu',hl']

end Bilayer.Signal
