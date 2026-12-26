module

public import Bilayer.Taper.Rebate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular.Taper
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

variable {C : Cover} {p : Price} {d : Shift} {q w : Weights} {s v : Totals}
variable {j l a e : ℤ} {r : ℝ}

def earned (s : Totals) (q w : Weights) (e : ℤ) (g r b : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
    (𝔼 k, density q w e u k) + b ≤ s.plane * planeC u + s.u * (g*rungC u) +
      ((s.fixed:ℝ) + r*s.extra)/2 + massAt q.w * peak u

theorem with_interest (hc : reversePrice C p d j l) (h : s.check p) (hv : check v d)
    (ha : Quintic.Upper p q e) (hb : Quintic.Lower p q e)
    (hac : ∀ b, Sharp.Upper b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hbc : ∀ b, Sharp.Lower b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hx : 0 ≤ (combine s v).extra) (ha₀ : 0 ≤ a)
    (hb₀ : 2*a*p.ref^2 ≤ -1000*(j+l)) (hg : 0 ≤ g) (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) :
    earned (combine s v) q w e g r (a*profit p.ref g) := by
  by_cases he : profit p.ref g ≤ 0
  · filter_upwards [Sharp.sum_bound h hv ha hb hac hbc hg hr hr'] with n hn
    intro u hu
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (by exact_mod_cast ha₀ : (0:ℝ) ≤ a) he)).trans (hn u hu)
  have hp := Totals.moves h
  have hj : (0:ℝ) < p.ref := by rw [Price.ratio] at hp; linarith
  obtain ⟨h₁,h₂⟩ := profit_le hj (lt_of_not_ge he)
  let θ := profit p.ref g/(p.ref:ℝ)^2
  have ht : 0 ≤ θ := div_nonneg (le_of_not_ge he) (sq_nonneg _)
  have htop := reverse_move hc.1 hp h₁ ht h₂
  have hm := Moving.sum_bound (C:=C) (j:=j) (l:=l) ⟨hc.1.1,hc.2⟩ htop h hv ha hb hac hbc
    hg (le_add_of_nonneg_right ht)
  have hv₀ : 2*(a:ℝ)*(p.ref:ℝ)^2 ≤ -1000*(j+(l:ℝ)) := by exact_mod_cast hb₀
  have hd : θ * (p.ref:ℝ)^2 = profit p.ref g := div_mul_cancel₀ _ (by positivity)
  have hs : 2*a*profit p.ref g ≤ θ*(-1000*(j+(l:ℝ))) := by
    rw [← hd]
    linarith only [mul_le_mul_of_nonneg_left hv₀ ht]
  have hz := le_mul_of_one_le_left (by exact_mod_cast hx : (0:ℝ) ≤ (combine s v).extra) hr
  filter_upwards [hm] with n hn
  intro u hu
  have hh := hn u hu
  simp only [shiftPrice,Totals.plane,Totals.extra,Totals.fixed] at hh hz ⊢
  push_cast at hh hz ⊢
  linarith only [hh,hs,hz]

/-- Add the three scalar terms without reevaluating the original Gram table. -/
def reward (A : Knot) (a : ℤ) : Knot :=
  { A with residual := Lin.mul 24 (bonus A.ref a) ++ A.residual }

theorem reward_point {m y : Lin} {b : ℤ}
    (h : (point p q s (m ++ bonus p.ref a) y b).Holds) :
    (reward (point p q s m y b) a).Holds := by
  refine ⟨h.1,h.2.1,?_⟩
  intro g r hg hr hr'
  filter_upwards [h.2.2 g r hg hr hr'] with n hn
  intro u hu
  have he := hn u hu
  simp only [reward,point,Signal.residue,Lin.val_compact,Lin.val_append,Lin.val_mul,Lin.val_diff] at he ⊢
  linarith only [he]

end Bilayer.Angular.Taper
