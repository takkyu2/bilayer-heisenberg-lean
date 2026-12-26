module

public import Bilayer.LevelFive.Verify.Finish

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace LevelFive
open Interior


theorem stable {n m : ℕ} {g t E : ℝ} {A : Series}
    (hG : G ≤ g) (hn : 0 < n) (ht : 0 < t) (he : t⁻¹ = 48*g) (hw : within m A)
    {u : ℝ → ℝ} (he₀ : 0 ≤ E) (h₄ : G+1/8-u t ≤ g)
    (hE : ∀ x ∈ Set.Ioc (0:ℝ) t, E + (V + M*(U-u x))*R < (48*x)⁻¹*R)
    (hS : E + (contactV + M*(U-u t))*innerR < g*innerR)
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Marker.Prepaid z₀ (u s) p a b R gain (centre n z₀ s A) ∧
      total (residual (48*s)⁻¹ z₀ (centre n z₀ s A)) ≤ (Fintype.card (Rung n):ℝ) * E)
    {X : Wave (box n g)} (hX : Ground (box n g) X) : RayleighGap (box n g) X (g-sharp) := by
  have hg := lt_of_lt_of_le (by norm_num [G] : 0 < G) hG
  have hr := Side.enclosed hn zpos hg ht he hw (by norm_num [b]) (by norm_num [R])
    tested hE hP
  obtain ⟨hu,hc,hd⟩ := hP t ⟨ht,le_rfl⟩
  have hp := real_profile zpos ht.le n A
  have ht' : 48*t = g⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  have hx : centre n z₀ t A + Diagram.delta n z₀ A t = cumulant (scaled z₀ n g⁻¹) := by
    rw [Diagram.delta,ht']; abel
  rw [ht',inv_inv] at hd
  apply gap_of_projected hn zpos (raised_nonneg hu.1) hg le_rfl _ hX
  exact fun _ hY => project hp hn hu hr.le hg hG h₄ hc hx hd hS he₀ hY

end LevelFive

end Bilayer.Triplet.Cluster.Stamp
