module

public import Bilayer.Tight.Debit

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Linear adjustment for the mean number of occupied neighbours -/

def Test (z U a b R V K L : ℝ) : Prop :=
  U ≤ 1 ∧ ∀ u ∈ Set.Icc (0:ℝ) U, ∀ w ∈ Set.Icc (0:ℝ) R, ∀ d : ℕ, d ≤ 4 →
    mixed z u a b R w d ≤ 6*(V+4*credit u + L*(d-4*w/R)) ∧
    tight z u (a+(R-w)) (b+w) d ≤ K+4*credit u

variable {n D m : ℕ} {z t g a b R V K L U E : ℝ} {c : Chart}
    {A : Series} {v : List (ℕ × ℕ)}

theorem no_exit (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (hE : E + V*R < g*R) (h : Test z U a b R V K L)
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
  have hv (d : ℕ) (had : d ≤ 4) := (h.2 _ hu _ ht'.range d had).1
  have hx : centre n z s A + delta n z A s =
      cumulant (scaled z n ((48*s)⁻¹)⁻¹) := by rw [delta,inv_inv]; abel
  let b' := total (hit (ex n) (hit 0 (delta n z A s)))
  have hv' (d : ℕ) (had : d ≤ 4) :
      mixed z (u s) a b R b' d ≤
        6*(V + 4*credit (u s)-L*(4*b'/R)) + 6*L*d :=
    (hv d had).trans_eq (by dsimp [b']; ring)
  have hy := required ht' hn hz hu.1 (hu.2.trans h.1) ha hb (hg.trans_le hsg) hc hx hd hv'
  have hh : L*(4*b'/R)*R = L*(4*b') := by field_simp
  change 6*((48*s)⁻¹+4*credit (u s))*R ≤ 6*E +
    6*(V+4*credit (u s)-L*(4*b'/R))*R+6*L*(4*b') at hy
  linarith only [hh,hE,hy,mul_le_mul_of_nonneg_right hsg hR.le]

theorem stable_tight (hn : 0 < n) (hz : 0 < z) (hg : 0 < g) (ht : 0 < t)
    (he : t⁻¹ = 48*g) (hw : within m A)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (hE : E + V*R < g*R) (h : Test z U a b R V K L)
    {u : ℝ → ℝ}
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Control z (u s) a b (centre n z s A) ∧
      total (residual (48*s)⁻¹ z (centre n z s A)) ≤ (Fintype.card (Rung n):ℝ) * E)
    {X : Wave (box n g)} (hX : Ground (box n g) X) : RayleighGap (box n g) X (g-K) := by
  have hr := no_exit hn hz hg ht he hw ha hb hR hE h hP
  obtain ⟨hu,hc,_⟩ := hP t ⟨ht,le_rfl⟩
  have hp := real_profile hz ht.le n A
  have ht' : 48*t = g⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  have hx : centre n z t A + delta n z A t = cumulant (scaled z n g⁻¹) := by
    rw [delta,ht']; abel
  let r := sizeAt n z A t
  have hn' : 0 ≤ R-r := sub_nonneg.mpr hr.le
  have hc' := enlarge hc (le_add_of_nonneg_right hn') le_rfl
  apply terminal_tight hp hn hz hu.1 (hu.2.trans h.1) (add_nonneg ha hn') hb hg hc' hx _ hX
  intro d hd
  have hsub (w : ℝ) : R-r+(r-w) = R-w := by ring
  rw [add_assoc,hsub]
  exact (h.2 _ hu _ ⟨hp.range.1,hp.range.2.trans hr.le⟩ d hd).2

end Bilayer.Triplet.Cluster.Diagram
