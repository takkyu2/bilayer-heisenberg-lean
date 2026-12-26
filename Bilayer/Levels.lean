module

public import Bilayer.Kernel

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer
open Translation Ward

/-! # Energy levels in the full spin space -/

variable {P : Period} {g J δ : ℝ} {n : ℕ}

theorem swapMatrix_apply (P : Period) (u : Wave P) :
    swapMatrix P *ᵥ u = swapAction u := by
  funext σ
  change (∑ τ, swapMatrix P σ τ * u τ) = _
  simp only [swapMatrix, Matrix.of_apply, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp

theorem Hamiltonian_apply (J : ℝ) (P : Period) (u : Wave P) :
    Hamiltonian J P *ᵥ u = (J : ℂ) • (Pauli.torus P).H u := by
  rw [Hamiltonian, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, swapMatrix_apply,
    Matrix.one_mulVec]
  funext σ
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Pauli.Bonds.H_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Pauli.torus, swapAction, exchange, weight, Complex.ofReal_sum]
  ring

theorem Hamiltonian_centered (J : ℝ) (P : Period) (u v : Wave P) (hu : mass u = 1) :
    Hamiltonian J P *ᵥ v = (J : ℂ) • (excitation P u *ᵥ v) + (physical J P u : ℂ) • v := by
  rw [Hamiltonian_apply, H_excitation u, smul_add, smul_smul, physical, hu, mul_one]
  push_cast
  rfl

theorem Hamiltonian_energy (J : ℝ) (P : Period) (v : Wave P) :
    (pairing v (Hamiltonian J P *ᵥ v)).re = physical J P v := by
  obtain ⟨u,hu⟩ := exists_ground P
  have hadd (x y : Wave P) : pairing v (x+y) = pairing v x + pairing v y := by
    simp [pairing, mul_add, sum_add_distrib]
  rw [Hamiltonian_centered J P u v hu.1, hadd, pairing_scale, pairing_scale, pairing_self,
      Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.ofReal_re,
      excitation_residue, residue_self, physical, physical, hu.1]
  ring

theorem E₀_eq (hJ : 0 < J) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    E₀ J g n = physical J (box n g) u := by
  apply IsLeast.csInf_eq
  refine ⟨⟨u,hu.1,rfl⟩, ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ((ground_iff_physical hJ).mp hu).2 v hv

theorem Hamiltonian_ground (hJ : 0 < J) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    Hamiltonian J (box n g) *ᵥ u = (E₀ J g n : ℂ) • u := by
  rw [Hamiltonian_centered J _ u _ hu.1, excitation_ground hu, smul_zero, zero_add, E₀_eq hJ hu]

theorem zflip_perp {u : Wave P} (hu : Sector 0 u) (i : Site P) :
    pairing u (zflip i u) = 0 ∧ mass (zflip i u) = mass u := by
  constructor
  · refine sum_eq_zero fun σ _ => ?_
    by_cases h : charge σ = 0
    · have hn : charge (toggle i σ) ≠ 0 := by
        rw [charge_toggle, h]
        cases σ i <;> norm_num [delta]
      rw [zflip_apply, hu _ hn, mul_zero]
    · simp [hu _ h]
  · exact Fintype.sum_equiv (toggleEquiv i) _ _ fun σ => by simp [toggleEquiv]

theorem perp_min (hg : 0 ≤ g) (J : ℝ) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    ∃ v : Wave (box n g), mass v = 1 ∧ pairing u v = 0 ∧
      ∀ w, mass w = 1 → pairing u w = 0 → physical J (box n g) v ≤ physical J (box n g) w := by
  let P := box n g
  let S := {v : Wave P | mass v = 1 ∧ pairing u v = 0}
  have hm : Continuous (mass (P := P)) := by unfold mass; fun_prop
  have he : Continuous (physical J P) := by unfold physical energy mass; fun_prop
  have hp : Continuous (pairing u) := by unfold pairing; fun_prop
  have hk : IsCompact S := by
    apply (isCompact_univ_pi (fun _ : Config P => isCompact_closedBall (0 : ℂ) 1)
      ).of_isClosed_subset ((isClosed_eq hm continuous_const).inter (isClosed_eq hp continuous_const))
    intro ψ h σ _
    rw [Metric.mem_closedBall, dist_zero_right]
    have hb : ‖ψ σ‖ ^ 2 ≤ mass ψ := Finset.single_le_sum
      (f := fun τ => ‖ψ τ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
    have h' : mass ψ = 1 := h.1
    nlinarith
  have hn : S.Nonempty := by
    obtain ⟨hp',hm'⟩ := zflip_perp (box_singlet hg hu).1 (0,false)
    exact ⟨_, hm'.trans hu.1, hp'⟩
  obtain ⟨v, hv, hmin⟩ := hk.exists_isMinOn hn he.continuousOn
  exact ⟨v,hv.1,hv.2,fun _ h₁ h₂ => hmin ⟨h₁,h₂⟩⟩

theorem E₁_attained (hg : 0 ≤ g) (J : ℝ) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    ∃ v : Wave (box n g), mass v = 1 ∧ pairing u v = 0 ∧
      E₁ J g n = physical J (box n g) v ∧
      ∀ w, mass w = 1 → pairing u w = 0 → E₁ J g n ≤ physical J (box n g) w := by
  obtain ⟨v,hv,ho,h⟩ := perp_min hg J hu
  have he : E₁ J g n = physical J (box n g) v := by
    apply IsLeast.csInf_eq
    refine ⟨⟨u,v,hu,hv,ho,rfl⟩,?_⟩
    rintro _ ⟨u',v',hu',hv',ho',rfl⟩
    obtain ⟨z,_,hz⟩ := box_unique hg hu' hu
    exact h v' hv' (by rw [hz, pairing_scale_left, ho', mul_zero])
  exact ⟨v,hv,ho,he,he.symm ▸ h⟩

theorem levels_strict (hg : 0 ≤ g) (hJ : 0 < J) (n : ℕ) : E₀ J g n < E₁ J g n := by
  obtain ⟨u,hu⟩ := exists_ground (box n g)
  obtain ⟨v,hv,ho,he,_⟩ := E₁_attained hg J hu
  rw [E₀_eq hJ hu, he]
  have h := ((ground_iff_physical hJ).mp hu).2
  apply (h v hv).lt_of_ne
  intro eq
  have hv' : Ground (box n g) v :=
    (ground_iff_physical hJ).mpr ⟨hv, fun w hw => eq.symm.trans_le (h w hw)⟩
  obtain ⟨z,hz,hv''⟩ := box_unique hg hu hv'
  rw [hv'',pairing_scale,pairing_self,hu.1,Complex.ofReal_one,mul_one] at ho
  simp [ho] at hz

theorem level_diff (hJ : 0 < J) {u : Wave (box n g)} (hu : Ground (box n g) u)
    (v : Wave (box n g)) (hv : mass v = 1) :
    physical J (box n g) v - E₀ J g n = J * (pairing v (excitation (box n g) u *ᵥ v)).re := by
  rw [E₀_eq hJ hu, physical, physical, hu.1, excitation_residue, residue_self, hv]
  ring

theorem UniformGap.levels (h : UniformGap g δ) (hg : 0 ≤ g) (hJ : 0 < J) (n : ℕ) :
    J * δ ≤ E₁ J g n - E₀ J g n := by
  obtain ⟨u,hu⟩ := exists_ground (box n g)
  obtain ⟨v,hv,ho,he,_⟩ := E₁_attained hg J hu
  rw [he, level_diff hJ hu v hv]
  have b := h n u hu v ho
  rw [hv,mul_one] at b
  exact mul_le_mul_of_nonneg_left b hJ.le

theorem levels_iff (hg : 0 ≤ g) (hJ : 0 < J) :
    UniformGap g δ ↔ ∀ n, J * δ ≤ E₁ J g n - E₀ J g n := by
  refine ⟨fun h => h.levels hg hJ,?_⟩
  intro h n u hu v ho
  rcases (mass_nonneg v).eq_or_lt with hm | hm
  · simp [mass_zero hm.symm,mass]
  let c : ℂ := ↑(Real.sqrt (mass v))⁻¹
  have hc : ‖c‖ ^ 2 = (mass v)⁻¹ := by
    simp [c, sq_abs, Real.sq_sqrt hm.le, inv_pow]
  have hm' : mass (c • v) = 1 := by rw [mass_scale, hc, inv_mul_cancel₀ hm.ne']
  obtain ⟨_,_,_,_,hl⟩ := E₁_attained hg J hu
  have h₁ := (h n).trans (sub_le_sub_right
    (hl _ hm' (by rw [pairing_scale,ho,mul_zero])) (E₀ J g n))
  rw [level_diff hJ hu _ hm', mul_le_mul_iff_right₀ hJ, excitation_residue, residue_scale, hc] at h₁
  rw [excitation_residue]
  calc
    _ ≤ (mass v)⁻¹ * residue (energy (box n g) u) v v / 2 * mass v :=
      mul_le_mul_of_nonneg_right h₁ hm.le
    _ = _ := by field_simp

end Bilayer
