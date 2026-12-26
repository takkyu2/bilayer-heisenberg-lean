module

public import Bilayer.Contour.Verify.Squeeze
public import Bilayer.Contour.Verify.Costs
public import Bilayer.Contact.Project

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Contour


theorem project {n : ℕ} {C Y T : BellVec n} {g u r w E : ℝ}
    (hy : Profile Y r w) (hn : 0 < n) (hu : u ∈ Set.Icc 0 U)
    (hr : r ≤ R) (hg : 0 < g) (hG : G ≤ g) (h₄ : G+1/8-u ≤ g)
    (hc : Marker.Prepaid z₀ u p a b R gain C)
    (hx : C+Y = cumulant (scaled z₀ n g⁻¹))
    (he : total (residual g z₀ C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hE : E + (contactV + M*(U-u))*innerR < g*innerR) (he₀ : 0 ≤ E)
    (hT : T 0 = 0) :
    total (stripVac (column z₀ (raised u) (cumulant (scaled z₀ n g⁻¹)) T)) +
      (g-sharp)*total T ≤ (g + 4*credit (raised u)) * total (number T) := by
  obtain ⟨hU,hz,hq,hp,hp',ha,_⟩ := tested
  have ha₀ : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hw : w ∈ Set.Icc 0 R := ⟨hy.range.1,hy.range.2.trans hr⟩
  have hh := squeeze hy hn hu hr hg hc hx he hE he₀
  have hc' := (hc.shrink zpos hb slope_le).enlarge hn zpos hu.1 (hu.2.trans hU) ha₀ hb hh
  have ht := hc'.terminal hy hn zpos (by linarith [hw.1,hw.2]) hu.1 (hu.2.trans hU) hb
  rw [add_assoc a,show slope w-r+(r-w) = slope w-w by ring,hx] at ht
  have hl := sub_nonneg.mpr (hy.range.2.trans hh)
  have fee (d : ℕ) (hd : d ≤ 4) :
      Marker.cost z₀ u p (a+(slope w-w)) (b+w) gain d ≤ tag u d + 4*credit (raised u) := by
    have h := Marker.tight_le gain zpos hu.1 hp (add_nonneg ha₀ hl) (add_nonneg hb hw.1) hd
    rw [val] at h
    exact h.trans (add_le_add (slope_price hu hw hd).1 le_rfl)
  refine Marker.square_projected ht hn zpos (by linarith [hw.2]) hq hu.1 (hu.2.trans hU)
    hp hp' (ha.trans (le_add_of_nonneg_right hl)) (add_nonneg hb hw.1)
    ((by norm_num [G,sharp] : sharp ≤ G).trans hG) (P:=largeP) (Q:=otherP)
    (by unfold G at hG; unfold sharp largeP otherP; linarith) ?_ ?_ ?_ ?_ hT
  · exact fun _ hd => (slope_price hu hw (by omega)).2 hd
  · exact fun d hd => (fee d hd).trans (add_le_add (charge_tag hG h₄ hd) le_rfl)
  · exact fun d hd => (fee d (by omega)).trans (add_le_add (at_three hd) le_rfl)
  · exact fun d hd he => (fee d (by omega)).trans (add_le_add (off_one hd he) le_rfl)

end Contour

end Bilayer.Triplet.Cluster.Stamp
