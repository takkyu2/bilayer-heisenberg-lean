module

public import Bilayer.Counted.Projected
public import Bilayer.Paths.Slope

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Counted
open Paths
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner

/-! # Classify the support size at the end of the radial path -/

def Adequate (G z U p a b R V K L M : ℝ) : Prop :=
  K ≤ G ∧ U ≤ 1/4 ∧ z^2 ≤ 1/2 ∧ 2/9 ≤ q z ∧ 0 ≤ p ∧ p ≤ 1/32 ∧ 18*stake z p ≤ a ∧
  (∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d ≤ 1,
    smallPrice z u (a+(R-w)) (b+w) d ≤ K + 4*credit u) ∧
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d : ℕ, d ≤ 4 →
    Paths.mixed z u p a b R w d ≤ 6*(V+M*(U-u)+4*credit (raised u) + L*(d-4*w/R)) ∧
    Paths.reduced z u p (a+(R-w)) (b+w) d ≤ charge G K 3 d + 4*credit (raised u)

variable {n D m : ℕ} {G p z t g a b R V K L U E M : ℝ} {c : Chart}
    {A : Series} {v : List (ℕ × ℕ)}

theorem Adequate.coarse (h : Adequate G z U p a b R V K L M) :
    Sloped z U p a b R V G L M := by
  rcases h with ⟨hK,hu,hz,hq,hp,hp',ha,_,h⟩
  refine ⟨hu,hz,hq,hp,hp',ha,?_⟩
  intro u hU w hw d hd
  obtain ⟨ht,hf⟩ := h u hU w hw d hd
  exact ⟨ht,hf.trans (add_le_add_left (sub_le_self _ (div_nonneg (sub_nonneg.mpr hK)
    (Nat.cast_nonneg _))) _)⟩

theorem stable_counted (hG : G ≤ g) (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (hb : 0 ≤ b) (hR : 0 < R)
    (h : Adequate G z U p a b R V K L M)
    {u : ℝ → ℝ}
    (hE : ∀ x ∈ Set.Ioc (0:ℝ) t, E + (V + M*(U-u x))*R < (48*x)⁻¹*R)
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Refined z (u s) p a b (centre n z s A) ∧
      total (residual (48*s)⁻¹ z (centre n z s A)) ≤ (Fintype.card (Rung n):ℝ) * E)
    {X : Wave (box n g)} (hX : Ground (box n g) X) : RayleighGap (box n g) X (g-K) := by
  have hr := stay_inside hn hz hg ht he hw hb hR h.coarse hE hP
  obtain ⟨hu,hc,_⟩ := hP t ⟨ht,le_rfl⟩
  have hp := real_profile hz ht.le n A
  have ht' : 48*t = g⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  have hx : centre n z t A + Diagram.delta n z A t = cumulant (scaled z n g⁻¹) := by
    rw [Diagram.delta,ht']; abel
  let r := sizeAt n z A t
  have hn' : 0 ≤ R-r := sub_nonneg.mpr hr.le
  have hc' := hc.enlarge (le_add_of_nonneg_right hn') le_rfl
  have hw := hp.range.2
  let w := total (hit (ex n) (hit 0 (Diagram.delta n z A t)))
  have hw₀ : w ∈ Set.Icc (0:ℝ) R := ⟨hp.range.1,hw.trans hr.le⟩
  have hsub : R-r+(r-w) = R-w := by ring
  have hc₀ := hc'.terminal hp
  change Refined z (u t) p (a+(R-r)+(r-w)) (b+w) _ at hc₀
  rw [add_assoc,hsub,hx] at hc₀
  rcases h with ⟨hK,hU,hz',hq,hp₀,hp',ha,hs,hf⟩
  apply gap_of_projected hn hz (raised_nonneg hu.1) hg hG _ hX
  intro Y hY
  exact bound hc₀ hn hz hz' hq hu.1 (hu.2.trans hU) hp₀ hp'
    (ha.trans (le_add_of_nonneg_right (sub_nonneg.mpr hw₀.2))) (add_nonneg hb hw₀.1)
    hK (hs _ hu _ hw₀) (fun d hd => (hf _ hu _ hw₀ d hd).2) hY

end Bilayer.Triplet.Cluster.Counted
