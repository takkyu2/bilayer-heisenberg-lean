module

public import Bilayer.Stride.Face
public import Bilayer.Stride.Scarce
public import Bilayer.Stride.Three
public import Bilayer.Contact.Project
public import Bilayer.Contact.Profile

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Translation Diagram Diagram.Compact Diagram.Weighted Spin Corner Counted Paths


namespace Below
open Interior


theorem lean_sparse {u r s : ℝ} (hu : u ∈ Set.Icc 0 U) (hr : r ∈ Set.Icc 0 R)
    (hs : s ∈ Set.Icc 0 fraction) (d : ℕ) (hd : d ≤ 4) :
    Stride.full z₀ u p a b r (s*r) gain d ≤
      6*(sparseV+M*(U-u)+4*credit (raised u)+sparseL*(d-4*s)) := by
  have hp : 0 ≤ p := by norm_num [p]
  have ha : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have h := mul_le_of_le_one_left hr.1
    (hs.2.trans (by norm_num [fraction] : fraction ≤ 1))
  have hw := mul_nonneg hs.1 hr.1
  refine (Stride.mean_le gain zpos hu.1 hp ha hb hw h hd).trans ?_
  have h₁ := measured_plus hu hr hs hd
  unfold mixed at h₁
  linarith only [h₁]

theorem narrow {n : ℕ} {C Y : BellVec n} {g u r w E : ℝ}
    (hy : Profile Y r w) (hn : 0 < n) (hu : u ∈ Set.Icc 0 U)
    (hr : r ≤ R) (hg : 0 < g)
    (hc : Marker.Prepaid z₀ u p a b R gain C)
    (hx : C+Y = cumulant (scaled z₀ n g⁻¹))
    (he : total (residual g z₀ C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hE : E + (sparseV + M*(U-u))*innerR < g*innerR) (he₀ : 0 ≤ E) :
    r ≤ slope w := by
  obtain ⟨hU,hz,hq,hp,hp',ha,hS,_⟩ := tested
  have h₀ := hy.range.1.trans hy.range.2
  have hb : 0 ≤ b := by norm_num [b]
  apply slope_bound hy.range.1 hr
  apply Stride.sparse (L:=sparseL) hy hn zpos (by linarith [hy.range.2])
    hq hu.1 (hu.2.trans hU) hp hp' ha hb hg (by linarith [hS _ hu]) (hc.shrink zpos hb hr) hx he
    hE (by norm_num [innerR]) he₀
  intro s hs hs' d hd
  rw [hs']
  exact lean_sparse hu ⟨h₀,hr⟩ hs d hd

theorem projected_plus {n : ℕ} {C Y T : BellVec n} {g u r w E : ℝ}
    (hy : Profile Y r w) (hn : 0 < n) (hu : u ∈ Set.Icc 0 U)
    (hr : r ≤ R) (hg : 0 < g) (hG : targetG ≤ g) (h₄ : G+1/8-u ≤ g)
    (hc : Marker.Prepaid z₀ u p a b R gain C)
    (hx : C+Y = cumulant (scaled z₀ n g⁻¹))
    (he : total (residual g z₀ C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hE : E + (sparseV + M*(U-u))*innerR < g*innerR) (he₀ : 0 ≤ E)
    (hT : T 0 = 0) :
    total (stripVac (column z₀ (raised u) (cumulant (scaled z₀ n g⁻¹)) T)) +
      (g-sharp)*total T ≤ (g + 4*credit (raised u)) * total (number T) := by
  obtain ⟨hU,hz,hq,hp,hp',ha,hS,_⟩ := tested
  have ha₀ : 0 ≤ a := by norm_num [a]
  have hb : 0 ≤ b := by norm_num [b]
  have hw : w ∈ Set.Icc 0 R := ⟨hy.range.1,hy.range.2.trans hr⟩
  have hh := narrow hy hn hu hr hg hc hx he hE he₀
  have ht := Marker.Exchange.expand hc hy hh (hw.2.trans (by norm_num [R,a])) hb
    (by linarith [hS _ hu,hw.1]) hn zpos (by linarith [hw.1,hw.2]) hu.1 (hu.2.trans hU)
  rw [hx] at ht
  have hl := sub_nonneg.mpr (hy.range.2.trans hh)
  have fee (d : ℕ) (hd : d ≤ 4) :
      Stride.amount z₀ u p (a+(slope w-w)) (b+w)
          (Marker.Exchange.reward z₀ u a b R (slope w) w gain) d ≤ columnRate u d + 4*credit (raised u) := by
    have h := Side.at_point (R:=R) gain zpos hu.1 hp ha₀ hb hw.1 (hy.range.2.trans hh) hd
    unfold Stride.amount
    linarith only [h,price_amount hu hw hd]
  refine Stride.projected ht hn zpos (by linarith [hw.2]) hq hu.1 (hu.2.trans hU)
    hp hp' (ha.trans (le_add_of_nonneg_right hl)) (add_nonneg hb hw.1)
    ((by norm_num [sharp,targetG] : sharp ≤ targetG).trans hG) (P:=pairP) (Q:=otherP)
    (by unfold sharp pairP otherP; unfold targetG at hG; linarith) ?_ ?_ ?_ ?_ hT
  · exact fun _ hd => (slope_price hu hw (by omega)).2 hd
  · exact fun d hd => (fee d hd).trans (add_le_add (shared_amount hG h₄ hd) le_rfl)
  · exact fun d hd => (fee d (by omega)).trans (add_le_add (top_three hd) le_rfl)
  · exact fun d hd he => (fee d (by omega)).trans (add_le_add (other_three hd he) le_rfl)

theorem stable_plus {n m : ℕ} {g k t E : ℝ} {A : Series}
    (hG : targetG ≤ g) (hk : g ≤ k) (hn : 0 < n) (ht : 0 < t) (he : t⁻¹ = 48*k) (hw : within m A)
    {u : ℝ → ℝ} (he₀ : 0 ≤ E) (h₄ : G+1/8-u t ≤ g)
    (hE : ∀ x ∈ Set.Ioc (0:ℝ) t, E + (V + M*(U-u x))*R < (48*x)⁻¹*R)
    (hF : E+(k-g)*(235/1000)+(regularV + M*(U-u t))*R < g*R)
    (hS : E+(k-g)*(235/1000) + (sparseV + M*(U-u t))*innerR < g*innerR)
    (hP : ∀ s ∈ Set.Ioc (0:ℝ) t, u s ∈ Set.Icc (0:ℝ) U ∧
      Marker.Prepaid z₀ (u s) p a b R gain (centre n z₀ s A) ∧
      total (residual (48*s)⁻¹ z₀ (centre n z₀ s A)) ≤ (Fintype.card (Rung n):ℝ) * E)
    {X : Wave (box n g)} (hX : Ground (box n g) X) : RayleighGap (box n g) X (g-sharp) := by
  have hg : 0 < g := by unfold targetG at hG; linarith
  have hr := Side.enclosed hn zpos (hg.trans_le hk) ht he hw (by norm_num [b]) (by norm_num [R])
    tested hE hP
  obtain ⟨hu,hc,hd⟩ := hP t ⟨ht,le_rfl⟩
  have ht' : 48*t = k⁻¹ := by apply inv_injective; rw [mul_inv,he,inv_inv]; ring
  rw [ht',inv_inv] at hd
  have hcost : a + b + 4 * stake z₀ (u t) ≤ 235/1000 := by
    rw [stake,val]
    have h := hu.2
    unfold a b Q
    unfold U at h
    linarith only [h]
  have hN := (Side.control_number hn zpos hu.1 hc.1.1.1).trans
    (mul_le_mul_of_nonneg_left hcost (by positivity))
  have hrad := Stride.propagate hn zpos hg hk ht' (by norm_num [b]) (by norm_num [R])
    tested (at_sphere hu) hu hc hr hd (by norm_num : (0:ℝ) ≤ 235/1000) hN hF
  have hy := Side.fixed_profile zpos (inv_nonneg.mpr hg.le) n A t
  have hx : centre n z₀ t A + Side.changeAt n z₀ A t g⁻¹ = cumulant (scaled z₀ n g⁻¹) := by
    rw [Side.changeAt]; abel
  have hpos := add_nonneg he₀ (mul_nonneg (sub_nonneg.mpr hk) (by norm_num : (0:ℝ) ≤ 235/1000))
  apply gap_of_projected hn zpos (raised_nonneg hu.1) hg le_rfl _ hX
  exact fun _ hY => projected_plus hy hn hu hrad.le hg hG h₄ hc hx (Side.residual_change hk hd hN)
    hS hpos hY

end Below

end Bilayer.Triplet.Cluster.Stamp
