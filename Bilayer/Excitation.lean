module

public import Spec
public import Bilayer.Measures

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Ward/Excitation.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Matrix Translation
open scoped Matrix ComplexOrder

variable {P : Period} {u : Wave P}

theorem exchange_iff (r : Cells P) (d : Fin 5) (σ τ : Config P) :
    τ ∘ exchange P r d = σ ↔ σ ∘ exchange P r d = τ := by
  constructor
  · intro h
    rw [← h, exchange_twice]
  · intro h
    rw [← h, exchange_twice]

theorem excitation_hermitian (P : Period) (u : Wave P) : (excitation P u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro σ τ
  have he (r : Cells P) (d : Fin 5) :
      (if τ ∘ exchange P r d = σ then (P.w d : ℂ) else 0) =
      (if σ ∘ exchange P r d = τ then (P.w d : ℂ) else 0) := by
    simp only [exchange_iff r d σ τ]
  simp only [excitation, swapMatrix, Matrix.of_apply, Complex.star_def, map_div₀, map_sub, map_sum,
    apply_ite (conj : ℂ →+* ℂ), map_zero, Complex.conj_ofReal, he, map_ofNat,
    show (τ = σ) = (σ = τ) from propext eq_comm]

theorem excitation_apply (P : Period) (u v : Wave P) (σ : Config P) :
    (excitation P u *ᵥ v) σ = (swapAction v σ - (energy P u : ℂ) * v σ) / 2 := by
  change (∑ τ, excitation P u σ τ * v τ) = _
  simp only [excitation, swapMatrix, Matrix.of_apply, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul,
    sum_mul, ← sum_div, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]
  simp

theorem excitation_ground (h : Ground P u) : excitation P u *ᵥ u = 0 := by
  funext σ
  rw [excitation_apply, (ground_minimizes h).eigen (ground_bottom h), sub_self, zero_div]
  rfl

theorem pairing_dot (u v : Wave P) : pairing u v = star u ⬝ᵥ v := rfl

theorem pairing_adjoint (A : Matrix (Config P) (Config P) ℂ) (u v : Wave P) :
    pairing u (A *ᵥ v) = pairing (Aᴴ *ᵥ u) v := by
  rw [pairing_dot, pairing_dot, star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

theorem pairing_conj (u v : Wave P) : conj (pairing v u) = pairing u v := by
  rw [pairing_dot, pairing_dot]
  exact (Matrix.star_dotProduct u v).symm

theorem pairing_real {A : Matrix (Config P) (Config P) ℂ} (hA : A.IsHermitian) (v : Wave P) :
    (pairing v (A *ᵥ v)).im = 0 := by
  rw [← Complex.conj_eq_iff_im, pairing_conj, pairing_adjoint, hA.eq]

theorem excitation_residue (P : Period) (u v : Wave P) :
    (pairing v (excitation P u *ᵥ v)).re = residue (energy P u) v v / 2 := by
  rw [residue_action, pairing, Complex.re_sum, sum_div]
  refine sum_congr rfl fun σ _ => ?_
  rw [excitation_apply, ← mul_div_assoc]
  simp

theorem excitation_psd (h : Ground P u) : (excitation P u).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (excitation_hermitian P u)
  intro v
  rw [← pairing_dot, Complex.nonneg_iff, excitation_residue]
  exact ⟨div_nonneg (ground_bottom h _) (by norm_num),
    (pairing_real (excitation_hermitian P u) v).symm⟩

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/Spectral.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Matrix Translation
open scoped Matrix ComplexOrder

variable {P : Period} {u : Wave P}

abbrev Basis (P : Period) := ↥(Matrix.unitaryGroup (Config P) ℂ)
abbrev Operator (P : Period) := Matrix (Config P) (Config P) ℂ

def diagIn (U : Basis P) (t : Config P → ℝ) : Operator P :=
  Unitary.conjStarAlgAut ℂ (Operator P) U (diagonal fun i => (t i : ℂ))

def coordinate (U : Basis P) (v : Wave P) := (U.val)ᴴ *ᵥ v

theorem spectral_basis (h : Ground P u) :
    ∃ (U : Basis P) (E : Config P → ℝ), (∀ i, 0 ≤ E i) ∧ excitation P u = diagIn U E := by
  have hp := excitation_psd h
  exact ⟨hp.isHermitian.eigenvectorUnitary, hp.isHermitian.eigenvalues,
    hp.eigenvalues_nonneg, hp.isHermitian.spectral_theorem⟩

theorem diagIn_const (U : Basis P) (c : ℝ) : diagIn U (fun _ => c) = (c : ℂ) • 1 := by
  rw [diagIn, ← smul_one_eq_diagonal, map_smul, map_one]

theorem diagIn_one (U : Basis P) : diagIn U (fun _ => 1) = 1 := by
  rw [diagIn_const]
  simp

theorem diagIn_mul (U : Basis P) (s t : Config P → ℝ) :
    diagIn U s * diagIn U t = diagIn U (fun i => s i * t i) := by
  simp only [diagIn, ← map_mul, diagonal_mul_diagonal, Complex.ofReal_mul]

theorem diagIn_add (U : Basis P) (s t : Config P → ℝ) :
    diagIn U s + diagIn U t = diagIn U (fun i => s i + t i) := by
  simp only [diagIn, ← map_add, diagonal_add, Complex.ofReal_add]

theorem diagIn_pow (U : Basis P) (t : Config P → ℝ) (k : ℕ) :
    diagIn U t ^ k = diagIn U (fun i => t i ^ k) := by
  unfold diagIn
  rw [← map_pow, diagonal_pow]
  simp only [Pi.pow_def, Complex.ofReal_pow]

theorem diagIn_inv (U : Basis P) (t : Config P → ℝ) (h : ∀ i, t i ≠ 0) :
    (diagIn U t)⁻¹ = diagIn U (fun i => (t i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagIn_mul]
  simp only [mul_inv_cancel₀ (h _), diagIn_one]

theorem diagIn_resolvent (U : Basis P) (E : Config P → ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    diagIn U E * (diagIn U E ^ 2 + ((ν : ℂ) ^ 2) • (1 : Operator P))⁻¹ =
      diagIn U (fun i => E i / (E i ^ 2 + ν ^ 2)) := by
  rw [← Complex.ofReal_pow, ← diagIn_const U, diagIn_pow, diagIn_add,
    diagIn_inv U _ (fun i => (show 0 < E i ^ 2 + ν^2 by positivity).ne'), diagIn_mul]
  simp only [div_eq_mul_inv]

theorem pairing_diagIn (U : Basis P) (s : Config P → ℝ) (v w : Wave P) :
    pairing v (diagIn U s *ᵥ w) =
      ∑ i, conj (coordinate U v i) * ((s i : ℂ) * coordinate U w i) := by
  rw [diagIn, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    pairing_adjoint, Matrix.star_eq_conjTranspose]
  simp only [pairing, coordinate, mulVec_diagonal]

theorem diagIn_quadratic (U : Basis P) (s : Config P → ℝ) (v : Wave P) :
    (pairing v (diagIn U s *ᵥ v)).re = ∑ i, s i * ‖coordinate U v i‖ ^ 2 := by
  rw [pairing_diagIn, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, self_dot]

def energyMoment (P : Period) (u v : Wave P) (k : ℕ) : ℝ :=
  (pairing v ((excitation P u ^ k) *ᵥ v)).re

theorem moment_expansion {U : Basis P} {E : Config P → ℝ} (h : excitation P u = diagIn U E)
    (v : Wave P) (k : ℕ) :
    energyMoment P u v k = ∑ i, E i ^ k * ‖coordinate U v i‖ ^ 2 := by
  rw [energyMoment, h, diagIn_pow, diagIn_quadratic]

theorem spectral_expansion {U : Basis P} {E : Config P → ℝ} (h : excitation P u = diagIn U E)
    (v : Wave P) {ν : ℝ} (hν : ν ≠ 0) :
    spectral P u v ν = ∑ i, (E i / (E i ^ 2 + ν^2)) * ‖coordinate U v i‖ ^ 2 := by
  unfold spectral
  dsimp only
  rw [h, diagIn_resolvent U E hν]
  exact diagIn_quadratic _ _ _

def responseMoment (P : Period) (u : Wave P) (α : ℝ × ℝ) (p : ℝ) (m k : ℕ) : ℝ :=
  (energyMoment P u (density P u α p m) (2*k+1) +
    energyMoment P u (density P u α (-p) m) (2*k+1)) / (2 * ((square m).card : ℝ) * p^2)

theorem response_discrete (h : Ground P u) (α : ℝ × ℝ) (p : ℝ) (m : ℕ) :
    ∃ w t : Config P → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ t i) ∧
      responseMoment P u α p m = moments w t ∧
      (fun ν => response P u α ν p m) = transform w t := by
  obtain ⟨U,E,hE,he⟩ := spectral_basis h
  let X := density P u α p m
  let Y := density P u α (-p) m
  let D := 2 * ((square m).card : ℝ) * p^2
  let w (i : Config P) := E i * (‖coordinate U X i‖ ^ 2 + ‖coordinate U Y i‖ ^ 2) / D
  let t (i : Config P) := E i ^ 2
  have hw (i : Config P) : 0 ≤ w i :=
    div_nonneg (mul_nonneg (hE i) (by positivity)) (by unfold D; positivity)
  have ht (i : Config P) : 0 ≤ t i := sq_nonneg _
  have hm : responseMoment P u α p m = moments w t := by
    funext k
    rw [responseMoment, moment_expansion he, moment_expansion he, ← sum_add_distrib,
      sum_div, moments]
    refine sum_congr rfl fun i _ => ?_
    unfold w t D X Y
    ring
  have hf : (fun ν => response P u α ν p m) = transform w t := by
    funext ν
    by_cases hν : ν = 0
    · simp [hν, response, transform, line]
    rw [response, spectral_expansion he _ hν, spectral_expansion he _ hν, ← sum_add_distrib,
      mul_sum, sum_div, transform]
    refine sum_congr rfl fun i _ => ?_
    unfold w t D X Y line
    ring
  exact ⟨w,t,hw,ht,hm,hf⟩

theorem response_represents (h : Ground P u) (α : ℝ × ℝ) (p : ℝ) (m : ℕ) :
    Represents (responseMoment P u α p m) (fun ν => response P u α ν p m) := by
  obtain ⟨w,t,hw,ht,hm,hf⟩ := response_discrete h α p m
  rw [hm, hf]
  exact represents_discrete hw ht

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/OpticalLimit.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

variable {g₀ : ℝ} {ω : State} {α : ℝ × ℝ} {ν p x y : ℝ} {m : ℕ}

theorem ProbeLimit.unique (h : Bulk g₀ ω) (hx : ProbeLimit g₀ ω α ν p m x)
    (hy : ProbeLimit g₀ ω α ν p m y) : x = y := by
  obtain ⟨P, ψ, hw⟩ := h
  exact tendsto_nhds_unique (hx P ψ hw) (hy P ψ hw)

theorem PlaneLimit.unique (h : Bulk g₀ ω) (hx : PlaneLimit g₀ ω α ν p x)
    (hy : PlaneLimit g₀ ω α ν p y) : x = y := by
  obtain ⟨f, hf, fx⟩ := hx
  obtain ⟨g, hg, gy⟩ := hy
  have he : f = g := funext fun k => (hf k).unique h (hg k)
  subst g
  exact tendsto_nhds_unique fx gy

theorem LongLimit.unique (h : Bulk g₀ ω) (hx : LongLimit g₀ ω α ν x)
    (hy : LongLimit g₀ ω α ν y) : x = y := by
  obtain ⟨f, hf, fx⟩ := hx
  obtain ⟨g, hg, gy⟩ := hy
  have he : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hf t ht).unique h (hg t ht)
  exact tendsto_nhds_unique (fx.congr' he) gy

theorem Optical.unique (h : Bulk g₀ ω) (hx : Optical g₀ ω α x) (hy : Optical g₀ ω α y) : x = y := by
  obtain ⟨f, hf, fx, _⟩ := hx
  obtain ⟨g, hg, gy, _⟩ := hy
  have he : f =ᶠ[𝓝[>] 0] g := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact LongLimit.unique h (hf t ht) (hg t ht)
  exact tendsto_nhds_unique (fx.congr' he) gy

theorem Optical.ward (hx : Optical g₀ ω α x) {a : ℝ}
    (h : ∀ ν z, 0 < ν → LongLimit g₀ ω α ν z → a ≤ z) : a ≤ x := by
  obtain ⟨f, hf, fx, _⟩ := hx
  apply ge_of_tendsto fx
  filter_upwards [self_mem_nhdsWithin] with ν hν
  exact h ν _ hν (hf ν hν)

end Bilayer
