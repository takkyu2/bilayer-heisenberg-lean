module

public import Bilayer.Quintic.Cone
public import Bilayer.Field.Interval

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open Signal.Blend (enough enough_ok line move line_le)

variable {n : ℕ} {g x y : ℝ} {u : Wave (box n g)}

variable {p q l r : ℤ}

def controls (l r : ℤ) (A B : Lin) : Quint :=
  ⟨part l r 0 A, part l r 1 A ++ part l r 0 B,
    part l r 2 A ++ part l r 1 B, part l r 3 A ++ part l r 2 B,
    part l r 4 A ++ part l r 3 B, part l r 4 B⟩

def splitTest (p q l r : ℤ) (A B : Lin) : Prop :=
  short A ∧ short B ∧ (controls l r A B).test p q

theorem splitTest_ok {A B : Lin} (hu : mass u = 1) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : y+x = 1) (he : 1000*g = l*y+r*x) (ht : splitTest p q l r A B) :
    0 ≤ y * Lin.val u A + x * Lin.val u B := by
  obtain ⟨ha,hb,h⟩ := ht
  have H := Quint.holds hu hx hy h
  simp only [Quint.eval,controls,Lin.val_append] at H
  apply nonneg_of_mul_nonneg_right _ (show (0:ℝ) < 1000000000000 by norm_num)
  linear_combination H - y * expand (u:=u) hs he ha - x * expand (u:=u) hs he hb

variable {A B : Knot} {e t j : ℕ}
def splitFits (p q : ℤ) (A B : Knot) (l r : ℤ) (e t j : ℕ) : Prop :=
  0 < l ∧ l < r ∧ A.ref ≤ l ∧ B.ref ≤ r ∧
    splitTest p q l r (Signal.Blend.line A l 0 0 e t j) (Signal.Blend.line B l r 1000 e t j)

theorem splitSolve (h : splitFits p q A B l r e t j)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y+x = 1) (hg : 1000*g = l*y+r*x)
    (hu : mass u = 1) (ha : 0 < A.gain) (hb : 0 < B.gain)
    (hA : Lin.val u (Signal.Blend.line A l 0 0 e t j) ≤
      100000000*l*A.gain*(peak u - (j:ℝ)/100000000))
    (hB : Lin.val u (Signal.Blend.line B l r 1000 e t j) ≤
      100000000*l*B.gain*(peak u - (j:ℝ)/100000000)) :
    (j:ℝ)/100000000 ≤ peak u := by
  have hm := splitTest_ok hu hx hy hs hg h.2.2.2.2
  have hl : 0 < (l:ℝ) := by exact_mod_cast h.1
  have hp : 0 < y*A.gain + x*B.gain :=
    by rcases hx.eq_or_lt with hc|hc
       · have hy' : 0 < y := by linarith
         positivity
       · positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 100000000*l*(y*A.gain + x*B.gain) by positivity)
  linear_combination hm + y*hA + x*hB

theorem splitField (ha : A.Holds) (hb : B.Holds)
    (h : splitFits p q A B l r 66877850 5754500 j) (hl : (l:ℝ)/1000 ≤ g) (hr : g ≤ (r:ℝ)/1000)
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
  filter_upwards [hA,hB,Field.lower hg] with n hA hB hF
  intro u h₀
  have he : ((66877850:ℕ):ℝ)/100000000 + ((5754500:ℕ):ℝ)/100000000 * g ≤ binding u := by
    apply le_trans _ (hF _ h₀).le
    unfold Field.base
    push_cast
    exact le_of_eq (by ring)
  apply splitSolve h hx hy hs eq h₀.1 ha.1 hb.1
  · exact line_le 1 hl' (by norm_num) ha.2.1 he (hA u h₀)
  · exact line_le a hl' (by unfold a; push_cast; field_simp; ring) hb.2.1 he (hB u h₀)

end Bilayer.Quintic
