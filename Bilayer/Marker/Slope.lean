module

public import Bilayer.Marker.Radial
public import Bilayer.Marker.Projected
public import Bilayer.Counted.Slope
public import Bilayer.Marker.Mono

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths

open Diagram Diagram.Compact Diagram.Weighted Counted

def Adequate (G z U p a b R V K L M : ℝ) (f : ℕ → ℝ) : Prop :=
  K ≤ G ∧ U ≤ 1/4 ∧ 2*z^2+b+R ≤ 1 ∧ 2/9 ≤ q z ∧ 0 ≤ p ∧ p ≤ 1/32 ∧ 18*stake z p ≤ a ∧
  (∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d ≤ 1,
    smallPrice z u (a+(R-w)) (b+w) d ≤ K + 4*credit u) ∧
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d : ℕ, d ≤ 4 →
    average z u p a b R w f d ≤ 6*(V+M*(U-u)+4*credit (raised u) + L*(d-4*w/R)) ∧
    cost z u p (a+(R-w)) (b+w) f d ≤ Counted.charge G K 3 d + 4*credit (raised u)

variable {f : ℕ → ℝ}
variable {n D m : ℕ} {G p z t g a b R V K L U E M : ℝ} {c : Chart}
    {A : Series} {v : List (ℕ × ℕ)}

theorem inside_bound (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (hb : 0 ≤ b) (hR : 0 < R)
    (h : Adequate G z U p a b R V K L M f)
    {u : ℝ → ℝ}
    (hE : ∀ x ∈ Set.Ioc (0:ℝ) t, E + (V + M*(U-u x))*R < (48*x)⁻¹*R)
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Prepaid z (u s) p a b R f (centre n z s A) ∧
      total (residual (48*s)⁻¹ z (centre n z s A)) ≤ (Fintype.card (Rung n):ℝ) * E) :
    sizeAt n z A t < R := by
  by_contra! hr
  obtain ⟨s,hs,hs'⟩ := intermediate_value_Icc ht.le (size_cont z n A t)
    (show R ∈ Set.Icc _ _ from ⟨by rw [size_start hw]; exact hR.le,hr⟩)
  have hp : 0 < s := hs.1.lt_of_ne fun h => hR.ne (by rw [← hs',← h,size_start hw])
  have hsg : g ≤ (48*s)⁻¹ := by
    have h₁ := one_div_le_one_div_of_le hp hs.2
    rw [one_div,one_div,he] at h₁
    rw [mul_inv]
    linarith
  have ht' := real_profile hz hp.le n A
  rw [hs'] at ht'
  obtain ⟨hu,hc,hd⟩ := hP s ⟨hp,hs.2⟩
  obtain ⟨_,hU,hz',hq,hp₀,hp',ha,_,hf⟩ := h
  have hv (d : ℕ) (had : d ≤ 4) := (hf _ hu _ ht'.range d had).1
  have hx : centre n z s A + Diagram.delta n z A s =
      cumulant (scaled z n ((48*s)⁻¹)⁻¹) := by rw [Diagram.delta,inv_inv]; abel
  let b' := total (hit (ex n) (hit 0 (Diagram.delta n z A s)))
  have hv' (d : ℕ) (had : d ≤ 4) :
      average z (u s) p a b R b' f d ≤
        6*(V + M*(U-u s) + 4*credit (raised (u s))-L*(4*b'/R)) + 6*L*d :=
    (hv d had).trans_eq (by dsimp [b']; ring)
  have hy := required ht' hn hz (by linarith [ht'.range.2]) hq hu.1 (hu.2.trans hU) hp₀ hp' ha hb (hg.trans_le hsg) hc hx hd hv'
  have hh : L*(4*b'/R)*R = L*(4*b') := by field_simp
  change 6*((48*s)⁻¹+4*credit (raised (u s)))*R ≤ 6*E +
    6*(V+M*(U-u s)+4*credit (raised (u s))-L*(4*b'/R))*R+6*L*(4*b') at hy
  linarith only [hh,hE s ⟨hp,hs.2⟩,hy]

theorem stable (hG : G ≤ g) (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (hb : 0 ≤ b) (hR : 0 < R)
    (h : Adequate G z U p a b R V K L M f)
    {u : ℝ → ℝ}
    (hE : ∀ x ∈ Set.Ioc (0:ℝ) t, E + (V + M*(U-u x))*R < (48*x)⁻¹*R)
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Prepaid z (u s) p a b R f (centre n z s A) ∧
      total (residual (48*s)⁻¹ z (centre n z s A)) ≤ (Fintype.card (Rung n):ℝ) * E)
    {X : Wave (box n g)} (hX : Ground (box n g) X) : RayleighGap (box n g) X (g-K) := by
  have hr := inside_bound hn hz hg ht he hw hb hR h hE hP
  obtain ⟨hu,hc,_⟩ := hP t ⟨ht,le_rfl⟩
  have hp := real_profile hz ht.le n A
  have ht' : 48*t = g⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  have hx : centre n z t A + Diagram.delta n z A t = cumulant (scaled z n g⁻¹) := by
    rw [Diagram.delta,ht']; abel
  let r := sizeAt n z A t
  rcases h with ⟨hK,hU,hz',hq,hp₀,hp',ha,hs,hf⟩
  have ha₀ : 0 ≤ a := le_trans (by have := stake_nonneg hz hp₀; positivity) ha
  have hc' := hc.enlarge hn hz hu.1 (hu.2.trans hU) ha₀ hb hr.le
  have hw := hp.range.2
  let w := total (hit (ex n) (hit 0 (Diagram.delta n z A t)))
  have hw₀ : w ∈ Set.Icc (0:ℝ) R := ⟨hp.range.1,hw.trans hr.le⟩
  have hsub : R-r+(r-w) = R-w := by ring
  have hc₀ := hc'.terminal hp hn hz (by linarith) hu.1 (hu.2.trans hU) hb
  change Grant z (u t) p (a+(R-r)+(r-w)) (b+w) f _ at hc₀
  rw [add_assoc,hsub,hx] at hc₀
  apply gap_of_projected hn hz (raised_nonneg hu.1) hg hG _ hX
  intro Y hY
  exact projected_bound hc₀ hn hz (by linarith [hw₀.2]) hq hu.1 (hu.2.trans hU) hp₀ hp'
    (ha.trans (le_add_of_nonneg_right (sub_nonneg.mpr hw₀.2))) (add_nonneg hb hw₀.1)
    hK (hs _ hu _ hw₀) (fun d hd => (hf _ hu _ hw₀ d hd).2) hY

end Bilayer.Triplet.Cluster.Marker
