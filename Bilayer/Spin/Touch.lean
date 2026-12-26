module

public import Bilayer.Spin.Shift

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # Combining annihilation and scattering before the norm estimate -/

theorem tangent {d A T Y p w : ℝ} (hd : 1 ≤ d) (hp : 0 ≤ p) (hp' : p ≤ 9/64)
    (hw : 1/2 ≤ w) (hy : 0 ≤ Y)
    (hA : A ≤ Real.sqrt (d*(d+2))*Y) (hT : A^2 ≤ d*T) :
    w*A*Y - p*T ≤ (w*Real.sqrt (d*(d+2)) - p*(d+2))*Y^2 := by
  have hd' : 0 < d := by linarith
  let Z := Real.sqrt (d*(d+2))
  have hz : Z^2 = d*(d+2) := Real.sq_sqrt (by positivity)
  have hz' : 0 ≤ Z := Real.sqrt_nonneg _
  have h₁ : Z ≤ (7/4)*d := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hz,hd]
  have h₂ : 0 ≤ w*d - 2*p*Z := by
    nlinarith only [mul_le_mul_of_nonneg_right hw hd'.le,hd,h₁,mul_le_mul_of_nonneg_right hp' hz']
  have h₃ := mul_nonneg h₂ (mul_nonneg (sub_nonneg.mpr hA) hy)
  have h₄ := mul_nonneg hp (sq_nonneg (A-Z*Y))
  have h₅ := mul_le_mul_of_nonneg_left hT hp
  have h₆ := congrArg (fun a => p*a*Y^2) hz
  change A ≤ Z*Y at hA
  change 0 ≤ _ * ((Z*Y-A)*Y) at h₃
  change w*A*Y-p*T ≤ (w*Z-p*(d+2))*Y^2
  apply le_of_mul_le_mul_left _ hd'
  linarith only [h₃,h₄,h₅,h₆]

def adjusted (u : ℝ) (i j : R) (x : Poly R) := active u i j x - (shift:ℂ) • x

theorem joint_star {u w : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hw : 1/2 ≤ w)
    (hi : i ∉ D) (hd : D.card ≤ 4) (hx : Lies M x) (hi' : i ∈ M) (hs : D ⊆ M) :
    total (∑ j ∈ D, adjusted u i j x) + w * ∑ j ∈ D, total (tracePair i j x) ≤
      (D.card * shift + rootTerm u D.card + w*Real.sqrt (D.card*((D.card:ℝ)+2))) * total x := by
  rcases D.eq_empty_or_nonempty with h|h
  · simp [h,total_zero,rootTerm]
  have hd' : 0 < D.card := card_pos.mpr h
  by_cases he : x = 0
  · simp [he,adjusted,active,total_zero]
  have hx' := (amp_nonneg x).lt_of_ne (Ne.symm (mt amp_eq_zero.mp he))
  have ha : Lies M (∑ j ∈ D, adjusted u i j x) :=
    Lies.sum _ _ (fun _ hj => (lies_active hx hi' (hs hj) u).sub (hx.smul _))
  have h₁ := shift_amp _ x (show (0:ℝ) < D.card by exact_mod_cast hd')
    (active_sum hu (by linarith) hi hx hi' hs)
  have h₂ := active_form_sum (u:=u) hi hd hx hi' hs
  have h₃ := tangent (p:=penalty u) (w:=w)
    (show (1:ℝ) ≤ D.card by exact_mod_cast hd') (by unfold penalty; positivity)
    (by unfold penalty; linarith) hw hx'.le (sum_traces hi x)
    (squared_sum _ _)
  rw [ha.total,hx.total,rootTerm,ite_eq_right hd'.ne']
  simp only [adjusted,sum_sub_distrib,sum_const,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,(lies_trace hx _ _).total]
  rw [Complex.ofReal_mul,Complex.ofReal_natCast] at h₁
  apply le_of_mul_le_mul_right _ hx'
  linarith only [h₁,h₂,h₃]

end Bilayer.Triplet.Cluster.Spin
