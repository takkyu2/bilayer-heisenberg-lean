module

public import Bilayer.Quintic.Sector
public import Bilayer.Triad.Merge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic.Fast
open Cert
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open Signal.Blend (enough enough_ok line move line_le)

variable {n : ℕ} {g x y : ℝ} {u : Wave (box n g)}

variable {p q l r : ℤ}

/-! The correlation keys in the two input lists are largely ordered.
Merge before compaction, preserving the evaluation even on unsorted
input. The special case q = 0 on the left uses the full interval. -/

def mix (A B : Lin) : Lin := Dynamic.Triad.weave (A.length+B.length) A B

theorem mix_val (A B : Lin) :
    Lin.val u (mix A B) = Lin.val u A + Lin.val u B :=
  Dynamic.Triad.weave_val _ A B

local infixr:65 " +++ " => mix

def wedge (C : Quint) (p q : ℤ) : Quint :=
  ⟨C.a,
    Lin.mul (5*q) C.a +++ Lin.mul p C.b,
    Lin.mul (10*q^2) C.a +++ Lin.mul (4*p*q) C.b +++ Lin.mul (p^2) C.c,
    Lin.mul (10*q^3) C.a +++ Lin.mul (6*p*q^2) C.b +++ Lin.mul (3*p^2*q) C.c +++ Lin.mul (p^3) C.d,
    Lin.mul (5*q^4) C.a +++ Lin.mul (4*p*q^3) C.b +++ Lin.mul (3*p^2*q^2) C.c +++
      Lin.mul (2*p^3*q) C.d +++ Lin.mul (p^4) C.e,
    Lin.mul (q^5) C.a +++ Lin.mul (p*q^4) C.b +++ Lin.mul (p^2*q^3) C.c +++
      Lin.mul (p^3*q^2) C.d +++ Lin.mul (p^4*q) C.e +++ Lin.mul (p^5) C.f⟩

theorem evaluate (C : Quint) (u : Wave (box n g)) (x y : ℝ) (p q : ℤ) :
    (wedge C p q).eval u x y = C.eval u (p*x) (y+q*x) := by
  rw [← Quint.evaluate]
  simp only [Quint.eval,wedge,Quint.wedge,mix_val,Lin.val_append,add_assoc]

theorem low {C : Quint} (hu : mass u = 1) (hx : 0 ≤ x) (hp : 0 < p)
    (ht : q*x ≤ p*y) (h : (wedge C p q).ok) : 0 ≤ C.eval u x y := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have he : 0 ≤ y-q*(x/p) := by
    rw [sub_nonneg,← mul_div_assoc,div_le_iff₀ hp',mul_comm y]
    exact ht
  have H := Quint.accepted hu (div_nonneg hx hp'.le) he h
  rwa [evaluate,mul_div_cancel₀ _ hp'.ne',sub_add_cancel] at H

def controls (l r : ℤ) (A B : Lin) : Quint :=
  ⟨part l r 0 A, part l r 1 A +++ part l r 0 B,
    part l r 2 A +++ part l r 1 B, part l r 3 A +++ part l r 2 B,
    part l r 4 A +++ part l r 3 B, part l r 4 B⟩

variable {rev : Bool}

def region (rev : Bool) (p q : ℤ) (C : Quint) : Prop :=
  if rev then (wedge C.rev q p).ok else if q = 0 then C.ok else (wedge C p q).ok

theorem restricted {C : Quint} (hu : mass u = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 < p) (hq : 0 < q ∨ rev = false) (hs : sector rev p q x y) (hc : region rev p q C) :
    0 ≤ C.eval u x y := by
  cases rev
  · by_cases h : q = 0
    · exact Quint.accepted hu hx hy (by simpa [region,h] using hc)
    exact low hu hx hp (q:=q) hs (by simpa [region,h] using hc)
  rw [← Quint.turn]
  exact low hu hy (p:=q) (q:=p) (by simpa using hq) hs hc

def coneTest (rev : Bool) (p q l r : ℤ) (A B : Lin) : Prop :=
  short A ∧ short B ∧ 0 < p ∧ (0 < q ∨ rev = false) ∧ region rev p q (controls l r A B)

theorem coneTest_ok {A B : Lin} (hu : mass u = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : y+x = 1) (he : 1000*g = l*y+r*x) (ha' : sector rev p q x y) (ht : coneTest rev p q l r A B) :
    0 ≤ y * Lin.val u A + x * Lin.val u B := by
  obtain ⟨ha,hb,hp,hq,h⟩ := ht
  have H := restricted hu hx hy hp hq ha' h
  simp only [Quint.eval,controls,mix_val] at H
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 1000000000000 by norm_num)
  linear_combination H - y * expand (u:=u) hs he ha - x * expand (u:=u) hs he hb

variable {A B : Knot} {e t j : ℕ}
def fitsSector (rev : Bool) (p q : ℤ) (A B : Knot) (l r : ℤ) (e t j : ℕ) : Prop :=
  0 < l ∧ l < r ∧ A.ref ≤ l ∧ B.ref ≤ r ∧
    coneTest rev p q l r (Signal.Blend.line A l 0 0 e t j) (Signal.Blend.line B l r 1000 e t j)

theorem sectorSolve (hv : sector rev p q x y) (h : fitsSector rev p q A B l r e t j)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y+x = 1) (hg : 1000*g = l*y+r*x)
    (hu : mass u = 1) (ha : 0 < A.gain) (hb : 0 < B.gain)
    (hA : Lin.val u (Signal.Blend.line A l 0 0 e t j) ≤
      100000000*l*A.gain*(peak u - (j:ℝ)/100000000))
    (hB : Lin.val u (Signal.Blend.line B l r 1000 e t j) ≤
      100000000*l*B.gain*(peak u - (j:ℝ)/100000000)) :
    (j:ℝ)/100000000 ≤ peak u := by
  have hm := coneTest_ok hu hx hy hs hg hv h.2.2.2.2
  have hl : 0 < (l:ℝ) := by exact_mod_cast h.1
  have hp : 0 < y*A.gain + x*B.gain :=
    by rcases hx.eq_or_lt with hc|hc
       · have hy' : 0 < y := by linarith
         positivity
       · positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 100000000*l*(y*A.gain + x*B.gain) by positivity)
  linear_combination hm + y*hA + x*hB

theorem sector_interval
    (lower : ∀ {g : ℝ}, 0 ≤ g →
      ∀ᶠ l : ℕ in atTop, ∀ u : Wave (box l g), Ground (box l g) u →
        (e:ℝ)/10^8 + g*((t:ℝ)/10^8) < binding u)
    (ha : A.Holds) (hb : B.Holds)
    (h : fitsSector rev p q A B l r e t j) (hl : (l:ℝ)/1000 ≤ g) (hr : g ≤ (r:ℝ)/1000)
    (hv : sector rev p q (1000*g-l) (r-1000*g))
    {ω : State} (hω : Bulk g ω) : (j:ℝ)/100000000 ≤ bragg ω := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast h.1
  have hr' : (l:ℝ) < r := by exact_mod_cast h.2.1
  have hg : 0 ≤ g := by linarith
  have ht : (A.ref:ℝ) ≤ l := by exact_mod_cast h.2.2.1
  have hu : (B.ref:ℝ) ≤ r := by exact_mod_cast h.2.2.2.1
  let a := 1+((r:ℝ)-1000*g)/l
  obtain ⟨h₁,h₂⟩ := move (r:=(r:ℝ)) (g:=g) hl' (by linarith) (by linarith)
  apply bragg_of_peak hω
  have hA := ha.2.2 g 1 hg le_rfl (by linarith)
  have hB := hb.2.2 g a hg h₁ (hu.trans h₂)
  let x := (1000*g-l)/(r-l:ℝ)
  let y := (r-1000*g)/(r-l:ℝ)
  have hp := sub_pos.mpr hr'
  have hx : 0 ≤ x := div_nonneg (by linarith) hp.le
  have hy : 0 ≤ y := div_nonneg (by linarith) hp.le
  have hs : y+x = 1 := by unfold x y; field_simp; ring
  have eq : 1000*g = l*y+r*x := by unfold x y; field_simp; ring
  filter_upwards [hA,hB,lower hg] with n hA hB hF
  intro u h₀
  have he : (e:ℝ)/100000000 + (t:ℝ)/100000000 * g ≤ binding u := by
    apply le_trans _ (hF _ h₀).le
    exact le_of_eq (by ring)
  have hp' : sector rev p q x y := by
    cases rev <;>
      simpa only [sector, Bool.false_eq_true, ↓reduceIte, x, y, ← mul_div_assoc,
        div_le_div_iff_of_pos_right hp] using hv
  apply sectorSolve hp' h hx hy hs eq h₀.1 ha.1 hb.1
  · exact line_le 1 hl' (by norm_num) ha.2.1 he (hA u h₀)
  · exact line_le a hl' (by unfold a; push_cast; field_simp; ring) hb.2.1 he (hB u h₀)

end Bilayer.Quintic.Fast
