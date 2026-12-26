module

public import Bilayer.Spectrum

public import Bilayer.Triplet.Symmetry

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

/-! # From two-rung column bounds to volume-independent estimates -/

theorem cost_le (n : ℕ) : cost n ≤ 1 := by unfold cost; split <;> norm_num

theorem sum_dressed (x y : BellVec n) :
    dressed (inPlane n) x y =
      (cost n : ℂ) • ∑ i, ∑ a : Bool, dressed (edge i (i+lattice n a)) x y := by
  simp only [inPlane, dressed_eq, LinearMap.smul_apply, LinearMap.sum_apply,
    mul_smul_comm, mul_sum]

theorem sum_fluct (x y : BellVec n) :
    fluct (inPlane n) x y =
      (cost n : ℂ) • ∑ i, ∑ a : Bool, fluct (edge i (i+lattice n a)) x y := by
  rw [fluct_eq,sum_dressed,sum_dressed,smul_mul_assoc,← smul_sub]
  simp only [fluct_eq,sum_mul,← sum_sub_distrib]

theorem cost_total (y : BellVec n) : total ((cost n : ℂ) • y) ≤ total y := by
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (cost_pos _)]
  exact mul_le_of_le_one_left (total_nonneg y) (cost_le _)

theorem vacuum_total (x : BellVec n) (V : ℝ)
    (h : ∀ (i : Rung n) (a : Bool),
      total (stripVac (dressed (edge i (i + lattice n a)) x 1)) ≤ V) :
    total (stripVac (dressed (inPlane n) x 1)) ≤
      (Fintype.card (Rung n) : ℝ) * (2 * V) := by
  rw [sum_dressed,map_smul,map_sum]
  apply (cost_total _).trans
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine (total_sum _ _).trans (sum_le_sum fun i _ => ?_)
  rw [map_sum]
  refine (total_sum _ _).trans ?_
  rw [Fintype.sum_bool,two_mul]
  exact add_le_add (h i true) (h i false)

theorem edge_count (y : BellVec n) :
    (∑ i : Rung n, ∑ a : Bool,
        (total (hit i y) + total (hit (i+lattice n a) y))) = 4 * total (number y) := by
  rw [sum_comm,total_number_eq]
  have he (a : Bool) : ∑ i, (total (hit i y) + total (hit (i+lattice n a) y)) =
      2 * ∑ i, total (hit i y) := by
    rw [sum_add_distrib,two_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.addRight (lattice n a)) _ _ fun i => rfl
  simp only [he,Fintype.sum_bool]
  ring

theorem fluct_total (x : BellVec n) (K : ℝ)
    (h : ∀ (i : Rung n) (a : Bool) (y : BellVec n),
      total (fluct (edge i (i+lattice n a)) x y) ≤
        K * (total (hit i y) + total (hit (i+lattice n a) y))) (y : BellVec n) :
    total (fluct (inPlane n) x y) ≤ 4*K * total (number y) := by
  rw [sum_fluct]
  refine (cost_total _).trans ((total_sum _ _).trans ?_)
  rw [mul_comm 4, mul_assoc, ← edge_count, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  exact (total_sum _ _).trans (sum_le_sum fun a _ => h i a y)

def offsetEnergy (n : ℕ) (g : ℝ) (u : SpinVec n) : ℂ :=
  ((g⁻¹:ℝ):ℂ) / 2 * (energy (box n g) u : ℂ) + (offset n g⁻¹ : ℂ)

theorem encode_eigen (hg : 0 < g) (u v : SpinVec n) {ε : ℝ}
    (h : excitation (box n g) u *ᵥ v = (ε : ℂ) • v) :
    Equation (inPlane n) g⁻¹ (encode v) (offsetEnergy n g u + ((g⁻¹*ε:ℝ):ℂ)) := by
  have he : path n g⁻¹ v = (offsetEnergy n g u + ((g⁻¹*ε:ℝ):ℂ)) • v := by
    funext σ
    have h' := congrFun h σ
    erw [Ward.excitation_apply (box n g) u v σ,Pi.smul_apply,smul_eq_mul] at h'
    rw [path_apply hg,Pi.smul_apply,smul_eq_mul,offsetEnergy,Complex.ofReal_mul]
    linear_combination ((g⁻¹:ℝ):ℂ) * h'
  rw [Equation,← encode_path,he,map_smul]

theorem branch_equation (hg : 0 < g) {u : SpinVec n} (hu : Ground (box n g) u) :
    Equation (inPlane n) g⁻¹ (branch n g⁻¹) (offsetEnergy n g u) := by
  have he := encode_eigen hg u u (ε := 0) (by rw [Ward.excitation_ground hu]; simp; rfl)
  rw [mul_zero,Complex.ofReal_zero,add_zero] at he
  rw [branch_ground hg hu,normalize, Equation,map_smul,map_smul,smul_comm ((g⁻¹:ℝ):ℂ),
      ← smul_add,he,smul_comm]

theorem exists_equation (n : ℕ) (ht : 0 < t) :
    ∃ e, Equation (inPlane n) t (branch n t) e := by
  obtain ⟨u,hu⟩ := exists_ground (box n t⁻¹)
  have h := branch_equation (inv_pos.mpr ht) (u := u) hu
  rw [inv_inv] at h
  exact ⟨_,h⟩

theorem radius_test (n : ℕ) (ht : 0 < t) (V : ℝ)
    (h : ∀ (i : Rung n) (a : Bool),
      total (stripVac (dressed (edge i (i+lattice n a)) (branch n t) 1)) ≤ V) :
    radius (branch n t) ≤ t * (2 * V) := by
  obtain ⟨e,he⟩ := exists_equation n ht
  have hR := mass_equation (branch_vac _ ht.le) he ht.le
  rw [weighted_branch n ht.le] at hR
  have hc : 0 < (Fintype.card (Rung n) : ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [hR, mul_left_comm (Fintype.card (Rung n) : ℝ)]
  exact mul_le_mul_of_nonneg_left (vacuum_total _ V h) ht.le

theorem confine {r T V : ℝ} (n : ℕ) (hr : 0 < r) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hsmall : T * (2 * V) < r)
    (h : ∀ t : ℝ, 0 < t → t ≤ T → radius (branch n t) = r →
      ∀ (i : Rung n) (a : Bool),
      total (stripVac (dressed (edge i (i+lattice n a)) (branch n t) 1)) ≤ V) :
    radius (branch n T) < r := by
  by_contra! hR
  have h₀ : radius (branch n 0) ≤ r := by rw [radius_zero]; exact hr.le
  obtain ⟨t,⟨ht,hT'⟩,hr'⟩ :=
    intermediate_value_Icc hT (radius_continuous n T) (show r ∈ Set.Icc _ _ from ⟨h₀,hR⟩)
  change radius (branch n t) = r at hr'
  have ht' : 0 < t := ht.lt_of_ne fun e => hr.ne (by rw [← hr', ← e, radius_zero])
  have h₁ := radius_test n ht' V (h t ht' hT' hr')
  have h₂ := mul_le_mul_of_nonneg_right hT' (show 0 ≤ 2 * V by positivity)
  exact hsmall.not_ge (hr' ▸ h₁.trans h₂)

theorem box_gap (hg : 0 < g) {K : ℝ}
    (h : ∀ (i : Rung n) (a : Bool) (y : BellVec n),
      total (fluct (edge i (i+lattice n a)) (branch n g⁻¹) y) ≤
        K * (total (hit i y) + total (hit (i+lattice n a) y)))
    {u : Wave (box n g)} (hu : Ground (box n g) u) :
    RayleighGap (box n g) u (g-4*K) := by
  apply gap_of_eigen hg.le hu
  intro ε v hp hv he
  have h₁ := encode_eigen hg (n := n) u v he
  have hn : encode (R := Rung n) v ≠ 0 :=
    fun h' => hv (encode_injective (R := Rung n) (h'.trans (map_zero (encode (R := Rung n))).symm))
  have hT := inv_pos.mpr hg
  have hh := excitation_bound (branch_vac n hT.le) (branch_equation hg (n := n) hu)
    hT.le (mul_pos hT hp) (fluct_total _ K h) hn h₁
  apply (mul_le_mul_iff_right₀ hT).mp
  rwa [mul_sub,inv_mul_cancel₀ hg.ne']

/-- First uniform estimate before distinguishing the local input sectors. -/
theorem baseline (hg : 1875/64 < g) : UniformGap g (g-1875/64) := by
  have hp : 0 < g := by linarith
  intro n u hu
  have hR : radius (branch n g⁻¹) < 1/4 := by
    refine confine (V := 1875/512) n (by norm_num) (by positivity) (by norm_num) ?_ ?_
    · rw [inv_mul_eq_div, div_lt_iff₀ hp]; linarith
    intro t ht _ hr i a
    have h (k : Rung n) : total (activity k (branch n t)) ≤ 1/4 :=
      (radius_eq ht.le k).trans_le hr.le
    refine (total_strip _).trans (( (edge_onPair _ _).dressed_bound
      (branch_vac n ht.le) (h i) (h _) (by norm_num : (0:ℝ) ≤ 3/2) (edge_bound _ _) 1).trans ?_)
    rw [total_one]; norm_num
  have h (k : Rung n) : total (activity k (branch n g⁻¹)) ≤ 1/4 :=
    (radius_eq (inv_pos.mpr hp).le k).trans_le hR.le
  rw [show 1875/64 = (4:ℝ) * (2 * (3/2) * (1+1/4)^4) by norm_num]
  apply box_gap hp _ hu
  intro i a y
  exact (edge_onPair _ _).fluct_bound (branch_vac _ (inv_pos.mpr hp).le) (h i) (h _)
    (by norm_num) (edge_bound _ _) y

end Bilayer.Triplet
