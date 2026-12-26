module

public import Bilayer.Cluster.Error
public import Bilayer.Cluster.Curve

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Confinement along the pair curve -/

def Tests (z U R V L K : ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) U, ∀ b ∈ Set.Icc (0:ℝ) R, ∀ d : ℕ, d ≤ 4 →
    blend z u 0 0 R b d ≤ 6*(V + 4*credit u + L*(d-4*b/R)) ∧
    price z u (R-b) b d ≤ K + 4*credit u

variable {g U R V L K : ℝ}

theorem pairError_mono (hz : 0 < z) (hu : u ∈ Set.Ioc (0:ℝ) U) :
    pairError z u ≤ pairError z U := by
  have h₀ := hu.1
  have h₁ := hu.2
  have h₂ := h₀.trans_le h₁
  have h₃ := q_pos hz
  unfold pairError
  dsimp only [loadPair,dropPair,stake,credit]
  gcongr

theorem Tests.no_crossing (ht : Tests z U R V L K)
    (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/4) (hg : 0 < g)
    (hr : 0 < R) (he : 2 * pairError z U + V * R < g * R)
    (hu : u ∈ Set.Ioc (0:ℝ) U) (hg' : scale g u = 1) :
    radius z u n (pathT u) < R := by
  by_contra! hd
  have hc := (radius_continuous z n hU).mono (Set.Icc_subset_Icc_right hu.2)
  have h₀ : radius z 0 n (pathT 0) ≤ R := by rw [radius_zero]; exact hr.le
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu.1.le hc
    (show R ∈ Set.Icc _ _ from ⟨h₀,hd⟩)
  change radius z v n (pathT v) = R at hv'
  have hp : 0 < v := hv.1.lt_of_ne fun h => hr.ne (by rw [← hv',← h,radius_zero])
  obtain ⟨w,hw,hw',hs⟩ := scale_earlier hu hg' (show v ∈ Set.Ioc _ _ from ⟨hp,hv.2⟩)
  have hpw := hg.trans_le hw
  rw [hw'] at hv'
  have hy := difference_profile (n:=n) hn hz v (inv_pos.mpr hpw).le
  rw [hv'] at hy
  let b := common z v (scaled z n w⁻¹)
  have hb : b ∈ Set.Icc (0:ℝ) R := hy.range
  have h₁ (d : ℕ) (hd : d ≤ 4) :
      blend z v 0 0 R b d ≤ 6*(V+4*credit v-L*(4*b/R)) + (6*L)*(d:ℝ) := by
    exact (ht v ⟨hp.le,hv.2.trans hu.2⟩ b hb d hd).1.trans_eq (by ring)
  have h₂ := necessary hy hn hz hp.le le_rfl le_rfl hpw (ref_control _ _ _)
    (ref_add _ _ _ _) (reference_error hn hz hp.le hs) h₁
  have h₃ := pairError_mono hz (show v ∈ Set.Ioc (0:ℝ) U from ⟨hp,hv.2.trans hu.2⟩)
  have hh : L*(4*b/R)*R = L*(4*b) := by field_simp
  change 6*(w+4*credit v)*R ≤ 6*(2*pairError z v) +
    6*(V+4*credit v-L*(4*b/R))*R + (6*L)*(4*b) at h₂
  linarith only [hh,h₂,h₃,he,mul_le_mul_of_nonneg_right hw hr.le]

theorem Tests.gap (ht : Tests z U R V L K)
    (hn : 0 < n) (hz : 0 < z) (hU : U ≤ 1/4) (hu : 0 ≤ U) (hg : 0 < g)
    (hr : 0 < R) (he : 2*pairError z U + V*R < g*R)
    (h : 1 ≤ scale g U) {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-K) := by
  obtain ⟨u,hu',he',hs⟩ := scale_exists hg hu h
  have hd := ht.no_crossing hn hz hU hg hr he hu' hs
  rw [he'] at hd
  have hy := difference_profile (n:=n) hn hz u (inv_pos.mpr hg).le
  let r := radius z u n g⁻¹
  let b := common z u (scaled z n g⁻¹)
  have ha : 0 ≤ R-r := sub_nonneg.mpr hd.le
  have hc : Control z u (R-r) 0 (refPair z u n) :=
    ⟨(ref_control _ _ _).1, fun i j _ => by simp [refPair,ha]⟩
  apply column_of_profile hy hn hz hu'.1.le ha le_rfl hg hc (ref_add _ _ _ _) _ hX
  intro d hd'
  have hb : b ∈ Set.Icc (0:ℝ) R := ⟨hy.range.1,hy.range.2.trans hd.le⟩
  rw [show R - r + (r-b) = R-b by ring,zero_add]
  exact (ht u ⟨hu'.1.le,hu'.2⟩ b hb d hd').2

end Bilayer.Triplet.Cluster
