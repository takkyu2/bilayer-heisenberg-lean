module

public import Bilayer.Angular.Tables
public import Bilayer.Angular.Sum

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! # Angular contributions to the finite dual inequality -/

def write (k : ℕ) : ℕ → Band → Lin
  | _, [] => []
  | m, h::p => Lin.mul h.1 (read k m false) ++ Lin.mul h.2 (read k m true) ++
      write k (m+1) p

def short (w : Weights) := w.w.length ≤ 3 ∧ w.v.length ≤ 3 ∧ w.b.length ≤ 3
instance (w : Weights) : Decidable (short w) := by unfold short; infer_instance

def addition (w : Weights) :=
  Lin.diff (write 0 0 w.w ++ write 2 0 w.v) (write 3 0 w.b)

def account (q w : Weights) (e d : ℤ) :=
  Lin.compact (Station.account q e d ++ addition w)

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn hg hu in
theorem write_val {k : ℕ} (hk : k=0 ∨ k=2 ∨ k=3) (m : ℕ) (B : Band)
    (hm : m+B.length ≤ 3) :
    Lin.val u (write k m B) = 𝔼 p,
      (4*zeta p)^m * amplitude (zeta p) (parityM p) B * (16*weight p.1) * spectrum u p k := by
  induction B generalizing m with
  | nil => simp [write,amplitude]
  | cons h B ih =>
    rw [List.length_cons] at hm
    have h' : m ≤ 2 := by omega
    simp only [write,Lin.val_append,Lin.val_mul,read_eq,row_val hn hg hu hk h',
      ih (m+1) (by omega),mul_expect,← expect_add_distrib]
    refine expect_congr rfl fun p _ => ?_
    simp only [symbol,ite_true,Bool.false_eq_true,ite_false,amplitude,pow_succ]
    ring

include hn hg hu in
theorem account_val {q w : Weights} {e d : ℤ} (hf : fits q) (hw : short w) :
    Lin.val u (account q w e d) = 𝔼 p, density q w e u p := by
  rw [account,Lin.val_compact,Lin.val_append,Station.account_val hn hg hu hf,
    addition,Lin.val_diff,Lin.val_append,
    write_val hn hg hu (.inl rfl) _ _ (by simpa using hw.1),
    write_val hn hg hu (.inr (.inl rfl)) _ _ (by simpa using hw.2.1),
    write_val hn hg hu (.inr (.inr rfl)) _ _ (by simpa using hw.2.2)]
  simp only [← expect_sub_distrib,← expect_add_distrib]
  refine expect_congr rfl fun p _ => ?_
  simp only [density,Signal.value,pow_zero]
  ring

theorem accepted {p : Price} {q w : Weights} {s v : Totals} {c : Shift}
    {m y : Lin} {a e d : ℤ} (ha : 0 ≤ a) (hk : 0 < massAt q.w)
    (hf : fits q) (hw : short w) (hs : s.check p) (hv : check v c)
    (hp : Quintic.Upper p q e) (hn : Quintic.Lower p q e)
    (hp' : Quintic.Upper (endpoint p c) (lifted q w) e)
    (hn' : Quintic.Lower (endpoint p c) (lifted q w) e)
    (hm : account q w e d = m) (hy : Positive y) :
    (point p q (combine s v) m y a).Holds := by
  subst m
  refine ⟨show 0 < 24*massAt q.w by positivity,show 0 ≤ 24*a by positivity,?_⟩
  intro g r hg hr h
  change (p.ref:ℝ) ≤ 1000*(r*g) at h
  have he := sum_bound hs hv hp hn hp' hn' hg hr (by rw [Price.ratio]; linarith)
  filter_upwards [he,large_side 12] with n he hl
  intro u hu
  have hb := binding_corr (by unfold side at hl; omega) hg hu
  have hl' := hy hl hu.1
  have hu' := he u hu
  rw [← account_val hl hg hu hf hw (e:=e) (d:=d)] at hu'
  simp only [point,Signal.residue,Lin.val_compact,Lin.val_append,Lin.val_mul,Lin.val_diff,Lin.val_c,
    Lin.val_shift,obs_plane hl hg hu,obs_rung hl hg hu,hb]
  push_cast
  linarith only [hu',hl']

end Bilayer.Angular
