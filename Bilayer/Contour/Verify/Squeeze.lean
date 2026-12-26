module

public import Bilayer.Contour.Verify.Measure
public import Bilayer.Contact.Profile

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Contour


theorem rate_sparse {u r s : ℝ} (hu : u ∈ Set.Icc 0 U) (hr : r ∈ Set.Icc 0 R)
    (hs : s ∈ Set.Icc 0 fraction) (d : ℕ) (hd : d ≤ 4) :
    Marker.average z₀ u p a b r (s*r) gain d ≤
      6*(contactV+M*(U-u)+4*credit (raised u)+contactL*(d-4*s)) := by
  have hp : 0 ≤ p := by norm_num [p]
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := sub_nonneg.mpr (mul_le_of_le_one_left hr.1
    (hs.2.trans (by norm_num [fraction] : fraction ≤ 1)))
  have hw := mul_nonneg hs.1 hr.1
  have hc := Marker.tight_le gain zpos hu.1 hp ha hb hd
  have hh := Marker.tight_le gain zpos hu.1 hp (add_nonneg ha (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) h))
    (add_nonneg hb (mul_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) hw)) hd
  have hf := Marker.tight_le gain zpos hu.1 hp (add_nonneg ha h) (add_nonneg hb hw) hd
  rw [val] at hc hh hf
  have h₁ := measured hu hr hs hd
  unfold Marker.average
  unfold mixed at h₁
  linarith only [h₁,hc,hh,hf]

theorem squeeze {n : ℕ} {C Y : BellVec n} {g u r w E : ℝ}
    (hy : Profile Y r w) (hn : 0 < n) (hu : u ∈ Set.Icc 0 U)
    (hr : r ≤ R) (hg : 0 < g)
    (hc : Marker.Prepaid z₀ u p a b R gain C)
    (hx : C+Y = cumulant (scaled z₀ n g⁻¹))
    (he : total (residual g z₀ C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hE : E + (contactV + M*(U-u))*innerR < g*innerR) (he₀ : 0 ≤ E) :
    r ≤ slope w := by
  obtain ⟨hU,hz,hq,hp,hp',ha,_⟩ := tested
  have h₀ := hy.range.1.trans hy.range.2
  have hb : 0 ≤ b := by norm_num [b]
  apply slope_bound hy.range.1 hr
  apply Marker.sparse_exclusion (L:=contactL) hy hn zpos (by linarith [hy.range.2])
    hq hu.1 (hu.2.trans hU) hp hp' ha hb hg (hc.shrink zpos hb hr) hx he
    hE (by norm_num [innerR]) he₀
  intro s hs hs' d hd
  rw [hs']
  exact rate_sparse hu ⟨h₀,hr⟩ hs d hd

end Contour

end Bilayer.Triplet.Cluster.Stamp
