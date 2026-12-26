module

public import Bilayer.Interior.Side.Fenced

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Marker Function Translation Spin Corner Paths
open Diagram Diagram.Compact Diagram.Weighted Counted

/-! Continue the inverse-coupling path with the comparison series fixed
at its last certified parameter. The physical coupling and ground vector
still vary. The additional residual is linear in the number operator. -/

variable {n : ℕ} {A : Series} {z u g k a b t E J : ℝ} {C : BellVec n}

theorem control_source (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u) (i : Rung n) :
    total (hit i (source z u n)) ≤ 4 * stake z u := by
  rw [source_links hn hz]
  refine (total_sum _ _).trans ?_
  have ha : ∀ j ∈ links i, total (deposit z u i j) = stake z u :=
    fun _ hj => deposit_total hz hu (link_ne hj)
  rw [sum_congr rfl ha,sum_const,link_count hn,nsmul_eq_mul]
  norm_num

theorem control_number (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hc : Control z u a b C) :
    total (number C) ≤ Fintype.card (Rung n) * (a + b + 4 * stake z u) := by
  rw [total_number_eq]
  have h (i : Rung n) : total (hit i C) ≤ a+b+4*stake z u := by
    let j := i + lattice n false
    obtain ⟨ha,hb⟩ := hc.2 i j (link_add i false)
    have he : total (hit i (C + source z u n)) ≤ a + b := by
      rw [total_split j]
      exact add_le_add ha hb
    have hid : hit i C = hit i (C + source z u n) - hit i (source z u n) := by
      rw [map_add,add_sub_cancel_right]
    rw [hid]
    exact (total_sub _ _).trans (add_le_add he (control_source hn hz hu i))
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s:=univ) (fun i _ => h i))

theorem residual_change (hle : g ≤ k)
    (hr : total (residual k z C) ≤ Fintype.card (Rung n) * E)
    (hJ : total (number C) ≤ Fintype.card (Rung n) * J) :
    total (residual g z C) ≤ Fintype.card (Rung n) * (E+(k-g)*J) := by
  have hid : residual g z C = residual k z C - stripVac (((k-g:ℝ):ℂ) • number C) := by
    rw [residual,residual,← map_sub,Complex.ofReal_sub,sub_smul]
    congr 1
    abel
  rw [hid]
  refine (total_sub _ _).trans ?_
  have hb := total_strip (((k-g:ℝ):ℂ) • number C)
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hle)] at hb
  exact (add_le_add hr (hb.trans (mul_le_mul_of_nonneg_left hJ
    (sub_nonneg.mpr hle)))).trans_eq (by ring)

def distanceAt (n : ℕ) (z : ℝ) (A : Series) (t x : ℝ) :=
  total (activity 0 (scaled z n x) - hit 0 (centre n z t A))

def changeAt (n : ℕ) (z : ℝ) (A : Series) (t x : ℝ) :=
  cumulant (scaled z n x) - centre n z t A

theorem distance_cont (n : ℕ) (z : ℝ) (A : Series) (t : ℝ)
    {l r : ℝ} (hl : 0 ≤ l) : ContinuousOn (distanceAt n z A t) (Set.Icc l r) :=
  continuous_total.comp_continuousOn
    (((continuous_activity 0).comp_continuousOn ((scaled_continuous z n r).mono
      (Set.Icc_subset_Icc hl le_rfl))).sub continuousOn_const)

theorem fixed_profile (hz : 0 < z) {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (A : Series) (t : ℝ) :
    Profile (changeAt n z A t x) (distanceAt n z A t x)
      (total (hit (ex n) (hit 0 (changeAt n z A t x)))) := by
  have he : distanceAt n z A t x = total (hit 0 (changeAt n z A t x)) := by
    rw [changeAt,map_sub,hit_cumulant (scaled_vac z n hx),distanceAt]
  rw [he]
  apply regular_profile
  · simpa only [neg_one_smul,sub_eq_add_neg,changeAt] using
      (isotropic_ground z n hx).join (centre_iso hz t n A) (-1)
  intro i b
  have hs : pull (place i b) (scaled z n x) = scaled z n x := by
    cases b
    · exact translated_scaled z hx i
    change pull ((flipAxis n).trans (Equiv.addLeft i)) _ = _
    rw [← pull_comp,flip_scaled _ _ hx,translated_scaled z hx]
  rw [changeAt,map_sub,map_sub,map_sub,hit_cumulant (scaled_vac z n hx),
    hit_cumulant (i:=i) (scaled_vac z n hx),pull_activity,pull_hit,hs,place_zero,
    centre,invariant_copies _ i b]

end Bilayer.Triplet.Cluster.Interior.Side
