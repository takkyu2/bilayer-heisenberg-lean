module

public import Bilayer.Triplet.Estimate
public import Bilayer.Triplet.Costs

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

/-! # Exact ground-state continuation in weighted coordinates -/

variable {z : ℝ}

def scaled (z : ℝ) (n : ℕ) (t : ℝ) : BellVec n := tilt z (branch n t)

theorem scaled_vac (z : ℝ) (n : ℕ) (ht : 0 ≤ t) : scaled z n t 0 = 1 := by
  rw [scaled,tilt_vac,branch_vac n ht]

theorem scaled_radius (z : ℝ) (ht : 0 ≤ t) (i : Rung n) :
    total (activity i (scaled z n t)) = radius (scaled z n t) := by
  have he (e : Equiv.Perm (Rung n)) (k : Key (Rung n)) :
      size (changeKey e k) = size k := by
    have hh : occ (changeKey e k) = (occ k).map e.symm.toEmbedding := by
      ext j
      simp [key_at]
    simp only [size,hh,card_map]
  have hp (e : Equiv.Perm (Rung n)) (x : BellVec n) :
      pull e (tilt z x) = tilt z (pull e x) := by
    ext k
    simp only [pull_apply,tilt_apply,he]
  unfold radius scaled
  rw [← total_pull (Equiv.addLeft i) (activity 0 _), pull_activity, hp, branch_shift n ht,
    show (Equiv.addLeft i) 0 = i from add_zero i]

theorem scaled_total (z : ℝ) (n : ℕ) (ht : 0 ≤ t) :
    total (weighted (scaled z n t)) = Fintype.card (Rung n) * radius (scaled z n t) := by
  rw [total_weighted (scaled_vac z n ht)]
  simp only [scaled_radius z ht,sum_const,card_univ,nsmul_eq_mul]

@[fun_prop] theorem tilt_continuous (n : ℕ) (z : ℝ) :
    Continuous (tilt (R := Rung n) z) := by
  refine continuous_poly fun k => ?_
  simp only [tilt_apply]
  fun_prop

theorem scaled_continuous (z : ℝ) (n : ℕ) (T : ℝ) :
    ContinuousOn (scaled z n) (Set.Icc 0 T) :=
  (tilt_continuous n z).comp_continuousOn (continuous_branch n T)

theorem scaled_r_continuous (z : ℝ) (n : ℕ) (T : ℝ) :
    ContinuousOn (fun t => radius (scaled z n t)) (Set.Icc 0 T) :=
  (continuous_total.comp (continuous_activity 0)).comp_continuousOn (scaled_continuous z n T)

@[simp] theorem scaled_zero (n : ℕ) (z : ℝ) : scaled z n 0 = 1 := by simp [scaled]

@[simp] theorem scaled_r_zero (n : ℕ) (z : ℝ) : radius (scaled z n 0) = 0 := by
  simp [radius,activity]

theorem scaled_dressed (z : ℝ) (x y : BellVec n) :
    dressed (adjusted z (inPlane n)) x y =
      (cost n : ℂ) • ∑ i, ∑ a : Bool, dressed (pairOp z i (i+lattice n a)) x y := by
  simp only [inPlane,dressed_eq,adjusted_eq,pairOp,LinearMap.smul_apply, LinearMap.sum_apply,
    map_smul,map_sum,mul_smul_comm, mul_sum]

theorem scaled_fluct (z : ℝ) (x y : BellVec n) :
    fluct (adjusted z (inPlane n)) x y =
      (cost n : ℂ) • ∑ i, ∑ a : Bool, fluct (pairOp z i (i+lattice n a)) x y := by
  rw [fluct_eq,scaled_dressed,scaled_dressed,smul_mul_assoc,← smul_sub]
  simp only [fluct_eq,sum_mul,← sum_sub_distrib]

theorem weighted_vacuum_total (x : BellVec n) (V : ℝ)
    (h : ∀ (i : Rung n) (a : Bool),
      total (stripVac (dressed (pairOp z i (i + lattice n a)) x 1)) ≤ V) :
    total (stripVac (dressed (adjusted z (inPlane n)) x 1)) ≤
      (Fintype.card (Rung n) : ℝ) * (2 * V * cost n) := by
  rw [scaled_dressed,map_smul,map_sum]
  rw [total_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cost_pos n),
      ← mul_assoc, mul_comm _ (cost n)]
  apply mul_le_mul_of_nonneg_left _ (cost_pos n).le
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine (total_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_sum]
  refine (total_sum _ _).trans ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h i true) (h i false)

theorem weighted_fluct_total (x : BellVec n) (K : ℝ)
    (h : ∀ (i : Rung n) (a : Bool) (y : BellVec n),
      total (fluct (pairOp z i (i+lattice n a)) x y) ≤
        K * (total (hit i y) + total (hit (i+lattice n a) y))) (y : BellVec n) :
    total (fluct (adjusted z (inPlane n)) x y) ≤ 4*K * cost n * total (number y) := by
  rw [scaled_fluct]
  rw [total_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (cost_pos n),
      mul_comm _ (cost n), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (cost_pos n).le
  refine (total_sum _ _).trans ?_
  rw [mul_comm 4, mul_assoc, ← edge_count, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact (total_sum _ _).trans (sum_le_sum fun a _ => h i a y)

theorem scaled_radius_test (hz : 0 < z) (n : ℕ) (ht : 0 < t) (V : ℝ)
    (h : ∀ (i : Rung n) (a : Bool),
      total (stripVac (dressed (pairOp z i (i+lattice n a)) (scaled z n t) 1)) ≤ V) :
    radius (scaled z n t) ≤ t * (2 * V * cost n) := by
  obtain ⟨e,he⟩ := exists_equation n ht
  have hR := mass_equation (scaled_vac z n ht.le) (he.tilted hz) ht.le
  rw [scaled_total z n ht.le] at hR
  have hc : 0 < (Fintype.card (Rung n) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [hR, mul_left_comm (Fintype.card (Rung n) : ℝ)]
  exact mul_le_mul_of_nonneg_left (weighted_vacuum_total _ V h) ht.le

theorem scaled_confine (hz : 0 < z) {r T V : ℝ} (n : ℕ) (hr : 0 < r) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hsmall : T * (2 * V * cost n) < r)
    (h : ∀ t : ℝ, 0 < t → t ≤ T → radius (scaled z n t) = r →
      ∀ (i : Rung n) (a : Bool),
      total (stripVac (dressed (pairOp z i (i+lattice n a)) (scaled z n t) 1)) ≤ V) :
    radius (scaled z n T) < r := by
  by_contra! hR
  have h₀ : radius (scaled z n 0) ≤ r := by rw [scaled_r_zero]; exact hr.le
  obtain ⟨t,⟨ht,hT'⟩,hr'⟩ :=
    intermediate_value_Icc hT (scaled_r_continuous z n T) (show r ∈ Set.Icc _ _ from ⟨h₀,hR⟩)
  change radius (scaled z n t) = r at hr'
  have ht' : 0 < t := ht.lt_of_ne fun e => hr.ne (by rw [← hr', ← e, scaled_r_zero])
  have h₁ := scaled_radius_test hz n ht' V (h t ht' hT' hr')
  have h₂ := mul_le_mul_of_nonneg_right hT' (show 0 ≤ 2 * V * cost n by have := cost_pos n; positivity)
  exact hsmall.not_ge (hr' ▸ h₁.trans h₂)

theorem scaled_box_gap (hz : 0 < z) (hg : 0 < g) {K : ℝ}
    (h : ∀ (i : Rung n) (a : Bool) (y : BellVec n),
      total (fluct (pairOp z i (i+lattice n a)) (scaled z n g⁻¹) y) ≤
        K * (total (hit i y) + total (hit (i+lattice n a) y)))
    {u : Wave (box n g)} (hu : Ground (box n g) u) :
    RayleighGap (box n g) u (g-4*K*cost n) := by
  apply gap_of_eigen hg.le hu
  intro ε v hp hv he
  have h₁ := encode_eigen hg (n := n) u v he
  have hn : encode (R := Rung n) v ≠ 0 :=
    fun h' => hv (encode_injective (R := Rung n) (h'.trans (map_zero (encode (R := Rung n))).symm))
  have hT := inv_pos.mpr hg
  have hn' : tilt z (encode (R := Rung n) v) ≠ 0 :=
    fun h' => hn (tilt_injective hz (h'.trans (map_zero _).symm))
  have hh := excitation_bound (scaled_vac z n hT.le) ((branch_equation hg (n := n) hu).tilted hz)
    hT.le (mul_pos hT hp) (weighted_fluct_total _ K h) hn' (h₁.tilted hz)
  apply (mul_le_mul_iff_right₀ hT).mp
  rwa [mul_sub,inv_mul_cancel₀ hg.ne']

end Bilayer.Triplet
