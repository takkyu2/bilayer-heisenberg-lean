module

public import Bilayer.Interior.Side.Simpson

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Marker Function Translation Spin Corner Paths

open Diagram Diagram.Compact Diagram.Weighted Counted

def Adequate (G z U p a b R V K L M : ℝ) (f : ℕ → ℝ) : Prop :=
  Fenced z U p a b R V L M f ∧ K ≤ G ∧ R ≤ a ∧
  (∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d ≤ 1,
    smallPrice z u (a+(R-w)) (b+w) d ≤ K + 4*credit u) ∧
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d : ℕ, d ≤ 4 →
    debit z u p a b R R w f d ≤ Counted.charge G K 3 d

variable {f : ℕ → ℝ}
variable {n D m : ℕ} {G p z t g a b R V K L U E M : ℝ} {c : Chart}
    {A : Series} {v : List (ℕ × ℕ)}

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
  have hr := enclosed hn hz hg ht he hw hb hR h.1 hE hP
  obtain ⟨hu,hc,_⟩ := hP t ⟨ht,le_rfl⟩
  have hp := real_profile hz ht.le n A
  have ht' : 48*t = g⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  have hx : centre n z t A + Diagram.delta n z A t = cumulant (scaled z n g⁻¹) := by
    rw [Diagram.delta,ht']; abel
  let r := sizeAt n z A t
  rcases h with ⟨⟨hU,hz',hq,hp₀,hp',ha,hS,_⟩,hK,hA,hs,hf⟩
  have ha₀ : 0 ≤ a := hR.le.trans hA
  let w := total (hit (ex n) (hit 0 (Diagram.delta n z A t)))
  have hw₀ : w ∈ Set.Icc (0:ℝ) R := ⟨hp.range.1,hp.range.2.trans hr.le⟩
  have hc₀ := Marker.Exchange.expand hc hp hr.le (hw₀.2.trans hA) hb
    (by linarith [hw₀.1,hS _ hu]) hn hz (by linarith) hu.1 (hu.2.trans hU)
  rw [hx] at hc₀
  apply gap_of_projected hn hz (raised_nonneg hu.1) hg hG _ hX
  intro Y hY
  have hn₀ (d : ℕ) (hd : d ≤ 4) := (at_point (R:=R) f hz hu.1 hp₀ ha₀ hb hw₀.1 hw₀.2 hd).trans
    (add_le_add (hf _ hu _ hw₀ d hd) le_rfl)
  have hn₁ (d : ℕ) (hd : d ≤ 2) :
      net z (u t) p (a+(R-w)) (b+w) (Marker.Exchange.reward z (u t) a b R R w f) d ≤
        (G-(G-K)/3) + 4*credit (raised (u t)) := by
    refine (hn₀ d (by omega)).trans_eq ?_
    rw [Counted.charge, max_eq_left (by omega : d + 1 ≤ 3)]
    norm_num
  refine projected hc₀ hn hz (by linarith [hw₀.2]) hq hu.1 (hu.2.trans hU) hp₀ hp'
    (ha.trans (le_add_of_nonneg_right (sub_nonneg.mpr hw₀.2))) (add_nonneg hb hw₀.1)
    hK (P:=G-(G-K)/3) (Q:=G-(G-K)/3) (by linarith) (hs _ hu _ hw₀)
    ?_ hn₁ (fun d hd _ => hn₁ d hd) hY
  intro d hd
  refine (hn₀ d hd).trans ?_
  interval_cases d <;> norm_num [Counted.charge,shared] <;> linarith

end Bilayer.Triplet.Cluster.Interior.Side
