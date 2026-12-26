module

public import Bilayer.Diagram.Near

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # A continuation test for any verified polynomial centre -/

def Bounds (z U a b R V K : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d : ℕ, d ≤ 4 →
    blend z u a b R w d ≤ 6*(V+4*credit u) ∧
    price z u (a+(R-w)) (b+w) d ≤ K+4*credit u

variable {n D m : ℕ} {z t g a b R V K U E : ℝ} {c : Chart}
    {A : Series} {v : List (ℕ × ℕ)}

theorem enlarge {C : BellVec n} {u a a' b b' : ℝ}
    (hc : Control z u a b C) (ha : a ≤ a') (hb : b ≤ b') : Control z u a' b' C :=
  ⟨hc.1,fun i j hj => ⟨(hc.2 i j hj).1.trans ha,(hc.2 i j hj).2.trans hb⟩⟩

theorem barrier (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (hE : E + V*R < g*R) (h : Bounds z U a b R V K)
    {u : ℝ → ℝ}
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Control z (u s) a b (centre n z s A) ∧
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
  have hv (d : ℕ) (had : d ≤ 4) := (h _ hu _ ht'.range d had).1
  have hx : centre n z s A + delta n z A s =
      cumulant (scaled z n ((48*s)⁻¹)⁻¹) := by rw [delta,inv_inv]; abel
  have hy := necessary (K:=6*(V+4*credit (u s))) (L:=0) ht' hn hz hu.1 ha hb
    (hg.trans_le hsg) hc hx hd (by simpa using hv)
  linarith only [hE,hy,mul_le_mul_of_nonneg_right hsg hR.le]

theorem stable (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (hE : E + V*R < g*R) (h : Bounds z U a b R V K)
    {u : ℝ → ℝ}
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Control z (u s) a b (centre n z s A) ∧
      total (residual (48*s)⁻¹ z (centre n z s A)) ≤ (Fintype.card (Rung n):ℝ) * E)
    {X : Wave (box n g)} (hX : Ground (box n g) X) : RayleighGap (box n g) X (g-K) := by
  have hr := barrier hn hz hg ht he hw ha hb hR hE h hP
  obtain ⟨hu,hc,_⟩ := hP t ⟨ht,le_rfl⟩
  have hp := real_profile hz ht.le n A
  have ht' : 48*t = g⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  have hx : centre n z t A + delta n z A t = cumulant (scaled z n g⁻¹) := by
    rw [delta,ht']; abel
  let r := sizeAt n z A t
  have hn' : 0 ≤ R-r := sub_nonneg.mpr hr.le
  have hc' := enlarge hc (le_add_of_nonneg_right hn') le_rfl
  apply column_of_profile hp hn hz hu.1 (add_nonneg ha hn') hb hg hc' hx _ hX
  intro d hd
  have hsub (w : ℝ) : R-r+(r-w) = R-w := by ring
  rw [add_assoc,hsub]
  exact (h _ hu _ ⟨hp.range.1,hp.range.2.trans hr.le⟩ d hd).2

end Bilayer.Triplet.Cluster.Diagram
