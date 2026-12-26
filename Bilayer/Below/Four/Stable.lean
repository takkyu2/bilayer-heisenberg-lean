module

public import Bilayer.Below.Four.Finish
public import Bilayer.Below.Frozen

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace InnerFour
open Interior


theorem stable {n m : ℕ} {g k t E : ℝ} {A : Series}
    (hG : 49752/10000 ≤ g) (hk : g ≤ k) (hn : 0 < n) (ht : 0 < t) (he : t⁻¹ = 48*k) (hw : within m A)
    {u : ℝ → ℝ} (he₀ : 0 ≤ E) (h₄ : G+1/8-u t ≤ g)
    (hE : ∀ x ∈ Set.Ioc (0:ℝ) t, E + (V + M*(U-u x))*R < (48*x)⁻¹*R)
    (hF : E+(k-g)*(238/1000)+(V + M*(U-u t))*R < g*R)
    (hS : E+(k-g)*(238/1000) + (contactV + M*(U-u t))*innerR < g*innerR)
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Marker.Prepaid z₀ (u s) p a b R gain (centre n z₀ s A) ∧
      total (residual (48*s)⁻¹ z₀ (centre n z₀ s A)) ≤ (Fintype.card (Rung n):ℝ) * E)
    {X : Wave (box n g)} (hX : Ground (box n g) X) : RayleighGap (box n g) X (g-sharp) := by
  have hg : 0 < g := by linarith
  have hr := Side.enclosed hn zpos (hg.trans_le hk) ht he hw (by norm_num [b]) (by norm_num [R])
    tested hE hP
  obtain ⟨hu,hc,hd⟩ := hP t ⟨ht,le_rfl⟩
  have ht' : 48*t = k⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  rw [ht',inv_inv] at hd
  have hcost : a + b + 4 * stake z₀ (u t) ≤ 238/1000 := by
    rw [stake,val]
    have h := hu.2
    unfold a b Q
    unfold U at h
    linarith only [h]
  have hN := (Side.control_number hn zpos hu.1 hc.1.1.1).trans
    (mul_le_mul_of_nonneg_left hcost (by positivity))
  have hrad := Side.frozen_enclosed hn zpos hg hk ht' (by norm_num [b]) (by norm_num [R])
    tested hu hc hr hd (by norm_num : (0:ℝ) ≤ 238/1000) hN hF
  have hy := Side.fixed_profile zpos (inv_nonneg.mpr hg.le) n A t
  have hx : centre n z₀ t A + Side.changeAt n z₀ A t g⁻¹ = cumulant (scaled z₀ n g⁻¹) := by
    rw [Side.changeAt]; abel
  have hpos := add_nonneg he₀ (mul_nonneg (sub_nonneg.mpr hk) (by norm_num : (0:ℝ) ≤ 238/1000))
  apply gap_of_projected hn zpos (raised_nonneg hu.1) hg le_rfl _ hX
  exact fun _ hY => project hy hn hu hrad.le hg hG h₄ hc hx (Side.residual_change hk hd hN)
    hS hpos hY

end InnerFour

end Bilayer.Triplet.Cluster.Stamp
