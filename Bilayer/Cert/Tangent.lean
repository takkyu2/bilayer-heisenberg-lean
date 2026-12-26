module

public import Bilayer.Cert.Ledger

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Cert
open Bilayer.Order

variable {n j : ℕ}


namespace Row
variable {q : Row}

/-! # Tangent bounds linear in the two bond correlations -/

theorem by_squares {w s m a b : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : w ≤ 0 ∨ (w*s)^2 ≤ 4*a*b*m^2) : w*s ≤ m * (a+b) := by
  rcases h with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hs).trans (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans (by nlinarith only [sq_nonneg ((a-b)*m)])

theorem tangent_plus (he : q.Upper) (hh : 0 ≤ val q.h) (hr : 0 ≤ val q.r)
    {z S c x : ℝ} (hz : -1 ≤ z) (hz' : z < 1) (hS : 0 ≤ S) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hir : 4*(1-z)*S^2 ≤ 2*(1+z)*c + x) :
    q.weight z 1 * S ≤ q.excl z * (2*(1+z)*(c+val q.h) + (x+val q.r)) := by
  let t := Real.sqrt (1-z)
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have ht' : t^2 = 1-z := Real.sq_sqrt (by linarith)
  let m := val q.k + t * poly q.plus z
  have hm : q.excl z * t = m := by
    rw [excl,ite_eq_right hz'.ne,incl,pole]
    change (poly q.plus z + val q.k * t⁻¹) * t = val q.k + t * poly q.plus z
    field_simp
    ring
  have hz₀ : 0 ≤ 1+z := by linarith
  have hb : 0 ≤ q.tangent z := by unfold tangent; positivity
  let a := 2*(1+z)*c + x
  have ha : 0 ≤ a := by unfold a; positivity
  obtain ⟨hm',hf⟩ := he t z ht.le (by linarith) (by linarith)
  have hk : q.weight z 1 * (t*S) ≤ m * (a + q.tangent z) := by
    refine by_squares (by positivity) hm' ha hb (hf.imp_right fun h => ?_)
    have h₁ := mul_le_mul_of_nonneg_right h (sq_nonneg (t*S))
    have h₂ := mul_le_mul_of_nonneg_right hir (show 0 ≤ 4*q.tangent z*m^2 by positivity)
    rw [mul_pow,ht'] at h₁
    rw [mul_pow (q.weight z 1),mul_pow t,ht']
    unfold a m at *
    linarith only [h₁,h₂]
  apply le_of_mul_le_mul_right _ ht
  rw [mul_right_comm (q.excl z),hm]
  unfold tangent at hk
  unfold a at hk
  linarith

theorem tangent_minus (he : q.Lower) (hh : 0 ≤ val q.h) (hl : 0 < val q.lo)
    {z S c : ℝ} (hz : -1 ≤ z) (hz' : z ≤ 1) (hS : 0 ≤ S) (hc : 0 ≤ c)
    (hir : 2*(1-z+val q.lo/2)*S^2 ≤ (1+z)*c) :
    q.weight z (-1) * S ≤ poly q.minus z * (c + val q.h) := by
  obtain ⟨hm,hf⟩ := he z hz hz'
  refine by_squares hS hm hc hh (hf.imp_right fun h => ?_)
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-z+val q.lo/2) by linarith)
  linarith [mul_le_mul_of_nonneg_right h hc,
    mul_le_mul_of_nonneg_right hir (sq_nonneg (q.weight z (-1)))]

end Row
end Bilayer.Cert
