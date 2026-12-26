module

public import Bilayer.Cert.Fuse

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Cert
open Bilayer.Order

variable {n j : ℕ}


/-! # Turning exact endpoint inequalities into an all-real interval theorem -/

structure Line where
  lo : ℝ
  w : ℝ
  h : ℝ
  k : ℝ
  f : ℝ
  r : ℝ

def Row.line (q : Row) (a b c : ℤ) : Line :=
  let T := val b + val c/2
  let U := val a/2
  let H := (4*(val q.av + val q.mix) + 4*val q.b - T) / 6
  ⟨val q.lo, q.weight 1 1, H, val q.d/4 + (1-val q.rung)/4 + val q.shift/3 - T * val q.h - U * val q.r,
    val q.rung + val q.c, U + (3/2)*H⟩

def Line.Holds (L : Line) : Prop :=
  0 < L.lo ∧ ∀ g : ℝ, L.lo ≤ g →
  ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
    L.h * binding u + L.k + (L.f - L.r*g) * rungC u ≤ L.w * peak u

theorem Row.holds {q : Row} {a b c : ℤ} (hop : q.Local) (h : q.Verified a b c) :
    (q.line a b c).Holds := by
  refine ⟨h.1,fun g hg => ?_⟩
  change val q.lo ≤ g at hg
  filter_upwards [Row.envelope hop h hg,eventually_gt_atTop 0] with n he hn
  intro u hu
  simp only [line,binding_corr hn (h.1.le.trans hg) hu]
  linarith only [he u hu]

namespace Line

def slack (L : Line) (g ρ e t : ℝ) := L.h * (e + t*g) + L.k - L.w * ρ

def Fits (L : Line) (g ρ e t : ℝ) : Prop :=
  0 < L.w ∧ 0 ≤ L.h ∧ 0 < L.r ∧ L.r * g ≤ L.f ∧ 0 ≤ L.slack g ρ e t

def Covers (A B : Line) (l r ρ e t : ℝ) : Prop :=
  l < r ∧ A.lo ≤ l ∧ B.lo ≤ l ∧ A.Fits l ρ e t ∧ B.Fits r ρ e t ∧
  0 ≤ B.r * A.slack r ρ e t + A.r * B.slack l ρ e t

variable {A B : Line} {l r ρ g e t : ℝ}

theorem interpolate (h : Covers A B l r ρ e t) (hl : l ≤ g) (hr : g ≤ r) :
    0 ≤ (r-g)*B.r*A.slack g ρ e t + (g-l)*A.r*B.slack g ρ e t := by
  obtain ⟨hlt,_,_,⟨_,_,ha,_,hs⟩,⟨_,_,hb,_,ht⟩,hc⟩ := h
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hr
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hlt)
  have h₁ := mul_nonneg (mul_nonneg (sq_nonneg (r-g)) hb.le) hs
  have h₂ := mul_nonneg (mul_nonneg (sq_nonneg (g-l)) ha.le) ht
  have h₃ := mul_nonneg (mul_nonneg hx hy) hc
  unfold slack at *
  linarith only [h₁,h₂,h₃]

theorem solve (h : Covers A B l r ρ e t) (hl : l ≤ g) (hr : g ≤ r)
    {v p E : ℝ} (hv : 0 ≤ v) (he : e + t*g ≤ E)
    (ha : A.h*E + A.k + (A.f-A.r*g) * v ≤ A.w*p)
    (hb : B.h*E + B.k + (B.f-B.r*g) * v ≤ B.w*p) : ρ ≤ p := by
  have hint := interpolate h hl hr
  obtain ⟨hlt,_,_,⟨hA,h₁,ha',ha₀,_⟩,⟨hB,h₂,hb',hb₀,_⟩,_⟩ := h
  have hx := sub_nonneg.mpr hl
  have hy := sub_nonneg.mpr hr
  have h₃ : A.slack g ρ e t + A.r*(l-g)*v ≤ A.w*(p-ρ) := by
    unfold slack
    linarith only [ha,mul_le_mul_of_nonneg_left he h₁,mul_le_mul_of_nonneg_right ha₀ hv]
  have h₄ : B.slack g ρ e t + B.r*(r-g)*v ≤ B.w*(p-ρ) := by
    unfold slack
    linarith only [hb,mul_le_mul_of_nonneg_left he h₂,mul_le_mul_of_nonneg_right hb₀ hv]
  have hpos : 0 < (r-g)*B.r*A.w + (g-l)*A.r*B.w := by
    rcases hl.eq_or_lt with h₅|h₅
    · subst g
      rw [sub_self,zero_mul,zero_mul,add_zero]
      positivity
    exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hpos
  linarith only [hint,mul_le_mul_of_nonneg_left h₃ (mul_nonneg hy hb'.le),
    mul_le_mul_of_nonneg_left h₄ (mul_nonneg hx ha'.le)]

def Trial (g e t : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ u : Wave (box n g), Ground (box n g) u → e + t*g ≤ binding u

theorem uniform_trial (hg : 0 ≤ g) : Trial g (609364/1000000) (152341/1000000) := by
  intro n hn u hu
  linarith [variational_152341 hn hg hu]

theorem interval (ha : A.Holds) (hb : B.Holds) (h : Covers A B l r ρ e t)
    (hl : l ≤ g) (hr : g ≤ r) (he : Trial g e t) {ω : State} (hω : Bulk g ω) : ρ ≤ bragg ω := by
  have ha' := h.2.1.trans hl
  have hb' := h.2.2.1.trans hl
  apply bragg_of_peak hω
  filter_upwards [ha.2 _ ha',hb.2 _ hb',eventually_gt_atTop 0] with n h₁ h₂ hn
  intro u hu
  exact solve h hl hr (rungC_nn (ha.1.le.trans ha') hu) (he n hn u hu) (h₁ u hu) (h₂ u hu)

end Line
end Bilayer.Cert
