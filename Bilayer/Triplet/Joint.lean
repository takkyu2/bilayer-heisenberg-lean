module

public import Bilayer.Triplet.Scaled

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

/-!
# A joint endpoint estimate valid on every even torus

At fixed r the common contribution p is r−s. The vacuum cost is a constant
plus a linear term and two nonnegative even powers. Bounding s²,s³,s⁴
by the secants suffices on the entire interval.
-/

theorem weighted_pieces {r t z : ℝ} (ht : 0 ≤ t) (hR : radius (scaled z n t) ≤ r)
    (i j : Rung n) :
    ∃ s ∈ Set.Icc (0:ℝ) r, total (single i j (scaled z n t)) ≤ s ∧
      total (single j i (scaled z n t)) ≤ s ∧ total (joint i j (scaled z n t)) ≤ r-s := by
  let x := scaled z n t
  have h₁ := split_total i j x
  have h₂ := split_total j i x
  rw [joint_symm (scaled_vac z n ht) j i] at h₂
  rw [scaled_radius z ht] at h₁ h₂
  have hp := total_nonneg (joint i j x)
  have hs := total_nonneg (single i j x)
  refine ⟨total (single i j x), ⟨hs,by linarith⟩, le_rfl, ?_, ?_⟩
  · exact (add_right_cancel (h₂.trans h₁.symm)).le
  · exact le_sub_iff_add_le'.mpr (h₁.trans_le hR)

theorem joint_gap {z r V K : ℝ} (hz : 0 < z) (hr : 0 < r)
    (hV : 0 ≤ V) (hg : 0 < g) (hsmall : 2*V*cost n < r*g)
    (htest : ∀ s ∈ Set.Icc (0:ℝ) r, emptyCost z s (r-s) ≤ V ∧
      singleCost z s (r-s) ≤ K ∧ occupiedCost z s (r-s) ≤ 2*K)
    {u : Wave (box n g)} (hu : Ground (box n g) u) :
    RayleighGap (box n g) u (g-4*K*cost n) := by
  have ht := inv_pos.mpr hg
  have hR : radius (scaled z n g⁻¹) < r := by
    refine scaled_confine hz n hr ht.le hV ?_ ?_
    · rwa [inv_mul_eq_div,div_lt_iff₀ hg]
    intro t ht' _ he i a
    obtain ⟨s,hs,h₁,h₂,h₃⟩ := weighted_pieces ht'.le he.le i (i+lattice n a)
    exact (vacuum_cost hz (site_ne i a) (scaled_vac z n ht'.le) h₁ h₂ h₃).trans
      (htest _ hs).1
  apply scaled_box_gap hz hg _ hu
  intro i a y
  obtain ⟨s,hs,h₁,h₂,h₃⟩ := weighted_pieces ht.le hR.le i (i+lattice n a)
  exact fluct_cost hz (site_ne i a) (scaled_vac z n ht.le) h₁ h₂ h₃
    (htest _ hs).2.1 (htest _ hs).2.2 y

def zeta := Real.sqrt (231/500)
theorem zeta_pos : 0 < zeta := by unfold zeta; positivity
theorem zeta_sq : zeta^2 = 231/500 := Real.sq_sqrt (by norm_num)

theorem interval_costs (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) (46/125)) :
    emptyCost zeta s (46/125-s) ≤ 16062/10000 ∧
    singleCost zeta s (46/125-s) ≤ 1091/500 ∧
    occupiedCost zeta s (46/125-s) ≤ 2*(1091/500) := by
  have h₂ := mul_le_mul_of_nonneg_left hs.2 hs.1
  have h₃ := mul_le_mul_of_nonneg_left hs.2 (sq_nonneg s)
  have h₄ := mul_le_mul_of_nonneg_left hs.2 (pow_nonneg hs.1 3)
  unfold emptyCost singleCost occupiedCost doubleCost annihilation expMass
  rw [zeta_sq]
  constructor
  · linarith only [h₂,h₃,h₄,hs.1,hs.2]
  constructor <;> linarith only [h₂,h₃,hs.1,hs.2]

theorem scaled_bound (hg : 873/100 * cost n ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u) :
    RayleighGap (box n g) u (g-1091/125 * cost n) := by
  have hc := cost_pos n
  rw [show (1091:ℝ)/125 = 4*(1091/500) by norm_num]
  exact joint_gap zeta_pos (by norm_num : (0:ℝ) < 46/125)
    (by norm_num : (0:ℝ) ≤ 16062/10000) (by linarith) (by linarith) interval_costs hu

theorem gap_873 (hg : 873/100 ≤ g) : UniformGap g (g-1091/125) := by
  intro n u hu v hv
  have h := cost_le n
  exact (mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg v)).trans
    (scaled_bound (by linarith) hu v hv)

/-- The simple graph on the 2×2 torus has only two planar neighbors per spin. -/
theorem side_two_levels {J : ℝ} (hg : 873/200 ≤ g) (hJ : 0 < J) :
    J*(g-1091/250) ≤ E₁ J g 0 - E₀ J g 0 := by
  obtain ⟨u,hu⟩ := exists_ground (box 0 g)
  obtain ⟨v,hv,ho,he,_⟩ := E₁_attained (by linarith : 0 ≤ g) J hu
  rw [he,level_diff hJ hu v hv]
  have h := scaled_bound (n := 0) (by unfold cost; norm_num; linarith) hu v ho
  rw [hv,mul_one,cost] at h
  norm_num at h
  exact mul_le_mul_of_nonneg_left (by linarith) hJ.le

theorem side_two_target {J : ℝ} (hg : 47/10 ≤ g) (hJ : 0 < J) :
    J*(g-939/200) ≤ E₁ J g 0 - E₀ J g 0 :=
  (mul_le_mul_of_nonneg_left (by linarith) hJ.le).trans (side_two_levels (by linarith) hJ)

end Bilayer.Triplet
