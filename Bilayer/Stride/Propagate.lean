module

public import Bilayer.Below.Frozen
public import Bilayer.Stride.Average

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stride
open Interior Interior.Side Marker Function Translation Spin Corner Paths
open Diagram Diagram.Compact Diagram.Weighted Counted

/-! The size at the endpoint of a certified interval can be propagated
to smaller couplings. The coefficients are held at the endpoint t. -/

variable {f : ℕ → ℝ} {n : ℕ}
variable {k g t z u p a b R U V L M E N : ℝ} {A : Series}

theorem propagate {V₀ : ℝ} {φ : ℝ → ℝ} (hn : 0 < n) (hz : 0 < z)
    (hg : 0 < g) (hk : g ≤ k) (ht : 48*t = k⁻¹)
    (hb : 0 ≤ b) (hR : 0 < R)
    (h : Fenced z U p a b R V₀ L M f)
    (hφ : ∀ w ∈ Set.Icc 0 R, ∀ d ≤ 4,
      Stride.full z u p a b R w f d ≤
      6*(V+M*(U-u)+4*credit (raised u)+φ w*((d:ℝ)-4*w/R)))
    (hu : u ∈ Set.Icc 0 U)
    (hc : Prepaid z u p a b R f (centre n z t A))
    (hstart : sizeAt n z A t < R)
    (hd : total (residual k z (centre n z t A)) ≤ Fintype.card (Rung n) * E)
    (hN : 0 ≤ N) (hcap : total (number (centre n z t A)) ≤ Fintype.card (Rung n) * N)
    (hE : E+(k-g)*N+(V+M*(U-u))*R < g*R) :
    distanceAt n z A t g⁻¹ < R := by
  have hkp := hg.trans_le hk
  have hi : k⁻¹ ≤ g⁻¹ := inv_anti₀ hg hk
  have h₀ : distanceAt n z A t k⁻¹ < R := by rw [← ht]; exact hstart
  by_contra! hr
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Icc hi
    (distance_cont n z A t (inv_pos.mpr hkp).le)
    (show R ∈ Set.Icc _ _ from ⟨h₀.le,hr⟩)
  have hp : 0 < x := lt_of_lt_of_le (inv_pos.mpr hkp) hx.1
  have hlow : g ≤ x⁻¹ := by simpa using inv_anti₀ hp hx.2
  have hhigh : x⁻¹ ≤ k := by simpa using inv_anti₀ (inv_pos.mpr hkp) hx.1
  have hy := fixed_profile hz hp.le n A t
  rw [hx'] at hy
  have he : total (residual x⁻¹ z (centre n z t A)) ≤
      (Fintype.card (Rung n):ℝ)*(E+(k-g)*N) :=
    (residual_change hhigh hd hcap).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub_left hlow k) hN))
      (by positivity))
  have hvac : centre n z t A + changeAt n z A t x =
      cumulant (scaled z n (x⁻¹)⁻¹) := by rw [changeAt,inv_inv]; abel
  obtain ⟨hU,hz',hq,hp₀,hp',ha,hS,_⟩ := h
  let w := total (hit (ex n) (hit 0 (changeAt n z A t x)))
  let P := φ w
  have hv (d : ℕ) (hd' : d ≤ 4) :
      Stride.full z u p a b R w f d ≤
      6*(V+M*(U-u)+4*credit (raised u)-P*(4*w/R))+6*P*d :=
    (hφ w hy.range d hd').trans_eq (by dsimp [P,w]; ring)
  have hh  := Stride.necessary hy hn hz (by linarith [hy.range.2]) hq hu.1
    (hu.2.trans hU) hp₀ hp' ha hb (inv_pos.mpr hp) (hS u hu) hc hvac he hv
  have heq : P*(4*w/R)*R = P*(4*w) := by field_simp
  change 6*(x⁻¹+4*credit (raised u))*R ≤ 6*(E+(k-g)*N) +
    6*(V+M*(U-u)+4*credit (raised u)-P*(4*w/R))*R+6*P*(4*w) at hh
  linarith only [heq,hE,hh,mul_le_mul_of_nonneg_right hlow hR.le]

end Bilayer.Triplet.Cluster.Stride
