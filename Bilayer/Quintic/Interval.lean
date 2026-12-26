module

public import Bilayer.Quintic.Margin
public import Bilayer.Signal.Long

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


/-! # The entire coupling interval from two fourth-moment estimates -/

open Signal.Blend (line move line_le)

variable {A B : Knot} {l r : ℤ} {e t j : ℕ} {z : ℕ → ℕ} {u : Wave (box n g)}

def fitsPair (A B : Knot) (l r : ℤ) (e t j : ℕ) : Prop :=
  0 < l ∧ l < r ∧ A.ref ≤ l ∧ B.ref ≤ r ∧
    test l r (line A l 0 0 e t j) (line B l r 1000 e t j)

theorem solve {x y : ℝ} (h : fitsPair A B l r e t j)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : y+x = 1) (hg : 1000*g = l*y+r*x)
    (hu : mass u = 1) (ha : 0 < A.gain) (hb : 0 < B.gain)
    (hA : Lin.val u (line A l 0 0 e t j) ≤
      100000000*l*A.gain*(peak u - (j:ℝ)/100000000))
    (hB : Lin.val u (line B l r 1000 e t j) ≤
      100000000*l*B.gain*(peak u - (j:ℝ)/100000000)) :
    (j:ℝ)/100000000 ≤ peak u := by
  have hm := test_ok hu hx hy hs hg h.2.2.2.2
  have hl : 0 < (l:ℝ) := by exact_mod_cast h.1
  have hp : 0 < y*A.gain + x*B.gain :=
    by rcases hx.eq_or_lt with hc|hc
       · have hy' : 0 < y := by linarith
         positivity
       · positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 100000000*l*(y*A.gain + x*B.gain) by positivity)
  linear_combination hm + y*hA + x*hB

theorem long_interval (ha : A.Holds) (hb : B.Holds) (hz : Range.Proven z e t)
    (h : fitsPair A B l r e t j) (hl : (l:ℝ)/1000 ≤ g) (hr : g ≤ (r:ℝ)/1000)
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
  filter_upwards [hA,hB,eventually_gt_atTop 7] with n hA hB hn
  intro u h₀
  have he := Range.long_trial hz hn hg h₀
  apply solve h hx hy hs eq h₀.1 ha.1 hb.1
  · exact line_le 1 hl' (by norm_num) ha.2.1 he (hA u h₀)
  · exact line_le a hl' (by unfold a; push_cast; field_simp; ring) hb.2.1 he (hB u h₀)

end Bilayer.Quintic
