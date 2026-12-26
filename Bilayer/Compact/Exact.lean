module

public import Bilayer.Compact.First

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {X Y Z V W : Parts} {c : Chart} {n D m : ℕ} {z t g : ℝ}

/-! # Compact polynomial evaluation is the physical vacuum column -/

def imageP (c : Chart) (D : ℕ) (V : Parts) :=
  responseP D (xP c D V) (yP c D V) (zP c D V)

theorem x_eq (hs : limited c) (hc : c.Fits n) (hz : 0 < z)
    (h : accepted c origin V) (D : ℕ) (t : ℝ) :
    calcSum n z t (expand (xP c D V)) =
      away (ex n) (hit 0 (centre n z t (expand V))) := by
  have hv := accepted_covered hs h
  have hx := calc_seriesAt hs h _ _ (excludes_eq right) D n z t
  rw [pt_origin,pt_right] at hx
  rw [pt_origin] at hv
  exact hx.trans (firstSide_eq hc hz hv t D)

theorem y_eq (hs : limited c) (hc : c.Fits n) (hz : 0 < z)
    (h : accepted c right V) (D : ℕ) (t : ℝ) :
    calcSum n z t (expand (yP c D V)) =
      away 0 (hit (ex n) (centre n z t (expand V))) := by
  have hv := accepted_covered hs h
  have hy := calc_seriesAt hs h _ _ (excludes_eq origin) D n z t
  rw [pt_origin,pt_right] at hy
  rw [pt_right] at hv
  exact hy.trans (otherSide_eq hc hz hv t D)

theorem z_eq (hs : limited c) (hc : c.Fits n) (hz : 0 < z)
    (h : accepted c origin V) (D : ℕ) (t : ℝ) :
    calcSum n z t (expand (zP c D V)) =
      hit (ex n) (hit 0 (centre n z t (expand V))) := by
  have hv := accepted_covered hs h
  have hx := calc_seriesAt hs h _ _ (includes_eq right) D n z t
  rw [pt_origin,pt_right] at hx
  rw [pt_origin] at hv
  exact hx.trans (centreBond_eq hc hz hv t D)

theorem exact_image (hs : limited c) (hc : c.Fits n) (hr : Range z t D)
    (h : checks c D V) :
    Valid n z t (expand (imageP c D V)) ∧
    copies n (calcSum n z t (expand (imageP c D V))) =
      (2:ℂ) • vacuumColumn z (centre n z t (expand V)) := by
  simp only [checks,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀,h₁⟩,hx⟩,hy⟩,hw⟩ := h
  have ha := weak_good hx
  have hb := weak_good hy
  have hd := strong_double hw
  rw [pt_origin,pt_right] at ha hb
  rw [imageP,expand_response]
  have hz := hr.pos
  refine ⟨valid_response hr hc ha hb hd (series_valid hr _ _ _ _ _) (series_valid hr _ _ _ _ _)
    (series_valid hr _ _ _ _ _),?_⟩
  rw [calc_response hc hz t _ ha hb hd,
    ← formula hz (east_ne n) (x_eq hs hc hz h₀ D t) (y_eq hs hc hz h₁ D t)
      (z_eq hs hc hz h₀ D t),
    map_smul,vacuum_eq z (show Invariant (centre n z t (expand V)) from invariant_copies _)]

end Bilayer.Triplet.Cluster.Diagram.Compact
