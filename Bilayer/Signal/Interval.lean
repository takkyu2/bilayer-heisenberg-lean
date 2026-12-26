module

public import Bilayer.Signal.Margin
public import Bilayer.Sweep.Trial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Adding the variational energy and the cost of moving the coupling -/

namespace Blend

def line (A : Knot) (l k d : ℤ) (e t j : ℕ) : Lin :=
  Lin.mul (100000000*l) A.residual ++
    Lin.c 0 (l*(A.h*e-100000000*(A.cost+A.extra)-A.gain*j)-100000000*k*A.extra) ++
    Lin.shift (Lin.c 0 (l*A.h*t+100000000*d*A.extra))

variable {A B : Knot} {l r k d : ℤ} {e t j : ℕ} {z : ℕ → ℕ} {u : Wave (box n g)}

theorem line_le (a : ℝ) (hl : 0 < (l:ℝ)) (h : l*a = l+k-d*g)
    (ha : 0 ≤ A.h)
    (he : (e:ℝ)/100000000 + (t:ℝ)/100000000*g ≤ binding u)
    (hA : Lin.val u A.residual + A.h*binding u - A.cost - a*A.extra ≤ A.gain*peak u) :
    Lin.val u (line A l k d e t j) ≤
      100000000*l*A.gain*(peak u - (j:ℝ)/100000000) := by
  simp only [line,Lin.val_append,Lin.val_mul,Lin.val_shift,Lin.val_c,obs_unit]
  push_cast
  have hp : 0 ≤ (A.h:ℝ) := by exact_mod_cast ha
  linear_combination (100000000*l)*hA + (100000000*l*A.h)*he +
    100000000*A.extra*h

def fitsPair (A B : Knot) (l r : ℤ) (e t j : ℕ) : Prop :=
  0 < l ∧ l < r ∧ A.ref ≤ l ∧ B.ref ≤ r ∧
    test l r (line A l 0 0 e t j) (line B l r 1000 e t j)

theorem move {l r : ℝ} (hl : 0 < l) (h : l ≤ 1000*g) (hr : 1000*g ≤ r) :
    1 ≤ 1+(r-1000*g)/l ∧ r ≤ 1000*((1+(r-1000*g)/l)*g) := by
  refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hr) hl.le),?_⟩
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]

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

theorem interval (ha : A.Holds) (hb : B.Holds) (hz : Sweep.Verified z e t)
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
  filter_upwards [hA,hB,eventually_gt_atTop 2] with n hA hB hn
  intro u h₀
  have he := Sweep.two_trial hz hn hg h₀
  apply solve h hx hy hs eq h₀.1 ha.1 hb.1
  · exact line_le 1 hl' (by norm_num) ha.2.1 he (hA u h₀)
  · exact line_le a hl' (by unfold a; push_cast; field_simp; ring) hb.2.1 he (hB u h₀)

end Blend
end Bilayer.Signal
