module

public import Bilayer.Levels
public import Bilayer.Optics

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer
open Translation Ward Matrix

/-! # A full-space gap forbids a zero-frequency optical atom -/

variable {P : Period} {g δ ε : ℝ} {n : ℕ} {ω : State}

def RayleighGap (P : Period) (u : Wave P) (δ : ℝ) : Prop :=
  ∀ v : Wave P, pairing u v = 0 →
    δ * mass v ≤ (pairing v (excitation P u *ᵥ v)).re

theorem eigen_perp {u v : Wave P} (hu : Ground P u)
    (he : excitation P u *ᵥ v = (ε : ℂ) • v) (hn : ε ≠ 0) : pairing u v = 0 := by
  have h := pairing_adjoint (excitation P u) u v
  rw [he, pairing_scale, (excitation_hermitian _ _).eq, excitation_ground hu,
    pairing_zero_left] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn)

theorem RayleighGap.eigen {u v : Wave P} (h : RayleighGap P u δ)
    (hu : Ground P u) (hv : v ≠ 0)
    (he : excitation P u *ᵥ v = (ε : ℂ) • v) (hn : ε ≠ 0) : δ ≤ ε := by
  have hp : 0 < mass v := (mass_nonneg _).lt_of_ne fun e => hv (mass_zero e.symm)
  have h' := h v (eigen_perp hu he hn)
  rw [he, pairing_scale, pairing_self, Complex.re_ofReal_mul, Complex.ofReal_re] at h'
  exact (mul_le_mul_iff_left₀ hp).mp h'

theorem col_eigen (U : Ward.Basis P) (E : Config P → ℝ) (i : Config P) :
    let v : Wave P := U.val *ᵥ Pi.single i 1
    v ≠ 0 ∧ diagIn U E *ᵥ v = (E i : ℂ) • v := by
  let v : Wave P := U.val *ᵥ Pi.single i 1
  have hc : star U.val *ᵥ v = Pi.single i 1 := by
    unfold v
    rw [mulVec_mulVec, Unitary.coe_star_mul_self, Matrix.one_mulVec]
  constructor
  · intro hz
    change v = 0 at hz
    rw [hz, mulVec_zero] at hc
    simpa using congrFun hc i
  · change diagIn U E *ᵥ v = _ • v
    rw [diagIn, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, hc, ← mulVec_mulVec,
      diagonal_mulVec_single, mul_one]
    have hs : (Pi.single i (E i : ℂ) : Wave P) = (E i : ℂ) • (Pi.single i 1 : Wave P) := by
      funext j
      by_cases hj : j = i <;> simp [hj]
    rw [hs, mulVec_smul]

theorem RayleighGap.spectral_bound {u : Wave P} (h : RayleighGap P u δ) (hu : Ground P u)
    (hd : 0 < δ) (v : Wave P) {ν : ℝ} (hν : 0 < ν) :
    spectral P u v ν ≤ (δ^2)⁻¹ * energyMoment P u v 1 := by
  obtain ⟨U,E,hE,he⟩ := spectral_basis hu
  rw [spectral_expansion he _ hν.ne', moment_expansion he, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pow_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rcases (hE i).eq_or_lt with hz|hp
  · rw [← hz,zero_div,mul_zero]
  obtain ⟨hv,he'⟩ := col_eigen U E i
  rw [← he] at he'
  have hd' := h.eigen hu hv he' hp.ne'
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_left hp.le (by positivity) (by nlinarith)

theorem RayleighGap.response_bound {u : Wave P} (h : RayleighGap P u δ) (hu : Ground P u)
    (hd : 0 < δ) (α : ℝ × ℝ) {ν : ℝ} (hν : 0 < ν) (p : ℝ) (m : ℕ) :
    response P u α ν p m ≤ (ν^2 * (δ^2)⁻¹) * responseMoment P u α p m 0 := by
  rw [response, responseMoment, ← mul_div_assoc, mul_assoc (ν^2), mul_add ((δ^2)⁻¹)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (h.spectral_bound hu hd _ hν) (h.spectral_bound hu hd _ hν))
    (sq_nonneg _)) (by positivity)

theorem UniformGap.long_bound (h : UniformGap g δ) (hd : 0 < δ) (hω : Bulk g ω)
    {ν z : ℝ} {α : ℝ × ℝ} (hν : 0 < ν) (hz : LongLimit g ω α ν z) :
    z ≤ (ν^2 * (δ^2)⁻¹) * longMoment g ω α 0 := by
  obtain ⟨f,hf,ht⟩ := hz
  refine le_of_tendsto_of_tendsto ht ((longMoment_tendsto hω α 0).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨a,ha,ha'⟩ := hf p hp
  refine le_of_tendsto_of_tendsto ha' ((planeMoment_tendsto g ω α p 0).const_mul _) ?_
  apply Eventually.of_forall
  intro m
  obtain ⟨N,u,hu⟩ := hω
  refine le_of_tendsto_of_tendsto (ha m N u hu)
    ((probeMoment_tendsto hu α p m 0).const_mul _) (Eventually.of_forall fun i => ?_)
  have hg : RayleighGap (box (N i) g) (u i) δ := h _ _ (hu.1 i).ground
  exact hg.response_bound (hu.1 i).ground hd α hν p m

theorem UniformGap.optical_zero (h : UniformGap g δ) (hd : 0 < δ) (hω : Bulk g ω)
    (α : ℝ × ℝ) : Optical g ω α 0 := by
  obtain ⟨D,hD,ho⟩ := optical_exists hω α
  suffices D ≤ 0 by rwa [← le_antisymm this hD]
  obtain ⟨f,hf,ht,_⟩ := ho
  have ht' : Tendsto (fun ν : ℝ => ν^2 * (δ^2)⁻¹ * longMoment g ω α 0)
      (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (((tendsto_id (x := 𝓝 (0:ℝ))).pow 2).mul_const
      ((δ^2)⁻¹)).mul_const (longMoment g ω α 0)
  apply le_of_tendsto_of_tendsto ht ht'
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact h.long_bound hd hω hν (hf ν hν)

end Bilayer
