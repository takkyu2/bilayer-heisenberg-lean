module

public import Bilayer.Triplet.Path

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


open Translation

variable {n : ℕ} {g t : ℝ}

/-!
# Continuity from the exact rung vacuum

There is no claim of uniform continuity in volume. For each fixed torus
the minimizing graph is compact over the path. Normalizing at the vacuum
makes its image single-valued, with no phase convention to differentiate.
-/

section Topology

variable {R X : Type} [Fintype R] [DecidableEq R] [TopologicalSpace X]

instance : TopologicalSpace (Poly R) := TopologicalSpace.induced Poly.val inferInstance

omit [Fintype R] [DecidableEq R] in
theorem continuous_poly {f : X → Poly R} (h : ∀ k, Continuous fun a => f a k) : Continuous f :=
  continuous_induced_rng.mpr (continuous_pi h)

omit [Fintype R] [DecidableEq R] in
@[fun_prop] theorem continuous_coeff (k : Key R) : Continuous (fun p : Poly R => p k) :=
  (continuous_apply k).comp (continuous_induced_dom (f := Poly.val))

instance : IsTopologicalRing (Poly R) where
  continuous_add := by
    refine continuous_poly fun k => ?_
    simp only [add_apply]
    fun_prop
  continuous_mul := by
    refine continuous_poly fun k => ?_
    simp only [mul_expand, Triplet.sum_apply, smul_apply]
    fun_prop
  continuous_neg := by
    refine continuous_poly fun k => ?_
    simp only [neg_apply]
    fun_prop

instance : ContinuousSMul ℂ (Poly R) where
  continuous_smul := by
    refine continuous_poly fun k => ?_
    simp only [smul_apply]
    fun_prop

@[fun_prop] theorem continuous_encode : Continuous (encode (R := R)) := by
  refine continuous_poly fun k => ?_
  simp only [encode_apply]
  fun_prop

@[fun_prop] theorem continuous_total : Continuous (total (R := R)) := by
  unfold total
  fun_prop

@[fun_prop] theorem continuous_reciprocal : Continuous (reciprocal (R := R)) := by
  unfold reciprocal
  fun_prop

@[fun_prop] theorem continuous_hit (i : R) : Continuous (hit i) := by
  refine continuous_poly fun k => ?_
  simp only [hit_apply]
  split <;> fun_prop

@[fun_prop] theorem continuous_activity (i : R) : Continuous (activity i) := by
  unfold activity
  fun_prop

end Topology

theorem spinMass_continuous : Continuous (spinMass (n := n)) := by unfold spinMass; fun_prop

theorem score_continuous : Continuous (fun p : ℝ × SpinVec n => score p.1 p.2) := by
  have h₁ := (countSpin n).continuous_of_finiteDimensional
  have h₂ := (planeSpin n).continuous_of_finiteDimensional
  simp only [score, path, LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul]
  fun_prop

theorem sphere_compact (n : ℕ) : IsCompact {u : SpinVec n | spinMass u = 1} := by
  apply (isCompact_univ_pi (fun _ : Bits (Rung n) => isCompact_closedBall (0 : ℂ) 1)
    ).of_isClosed_subset (isClosed_eq spinMass_continuous continuous_const)
  intro u h σ _
  rw [Metric.mem_closedBall, dist_zero_right]
  have hb : ‖u σ‖ ^ 2 ≤ spinMass u := Finset.single_le_sum
    (f := fun τ => ‖u τ‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ σ)
  change spinMass u = 1 at h
  nlinarith

theorem exists_lowest (n : ℕ) (t : ℝ) : ∃ u : SpinVec n, Lowest t u := by
  obtain ⟨v,hv,_⟩ := zero_trial n
  have hc : Continuous (score (n := n) t) :=
    score_continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨u,hu,h⟩ := (sphere_compact n).exists_isMinOn ⟨v,hv⟩ hc.continuousOn
  exact ⟨u,hu,fun _ h' => h h'⟩

def minimizing (n : ℕ) (T : ℝ) := {p : ℝ × SpinVec n | p.1 ∈ Set.Icc (0:ℝ) T ∧ Lowest p.1 p.2}

theorem compact_minimizing (n : ℕ) (T : ℝ) : IsCompact (minimizing n T) := by
  have h : minimizing n T = (Set.Icc (0:ℝ) T ×ˢ {u : SpinVec n | spinMass u = 1}) ∩
      (⋂ v : SpinVec n, ⋂ _ : spinMass v = 1, {p | score p.1 p.2 ≤ score p.1 v}) := by
    ext p
    simp only [minimizing,Lowest,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_prod,
      Set.mem_iInter,and_assoc]
  rw [h]
  apply (isCompact_Icc.prod (sphere_compact n)).inter_right
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_le score_continuous (score_continuous.comp (continuous_fst.prodMk continuous_const))

def normalize (u : SpinVec n) := (encode u 0)⁻¹ • encode u

theorem Lowest.nonzero {u : SpinVec n} (h : Lowest t u) (ht : 0 ≤ t) : encode u 0 ≠ 0 := by
  rcases ht.eq_or_lt with rfl | hp
  · exact h.zero.1
  rw [← inv_inv t] at h
  exact vacuum_nonzero (inv_pos.mpr hp) ((lowest_iff (inv_pos.mpr hp) _).mp h)

theorem Lowest.normalize_vac {u : SpinVec n} (h : Lowest t u) (ht : 0 ≤ t) :
    normalize u 0 = 1 := by rw [normalize,smul_apply,inv_mul_cancel₀ (h.nonzero ht)]

theorem Lowest.normalize_zero {u : SpinVec n} (h : Lowest 0 u) : normalize u = 1 := by
  unfold normalize
  nth_rw 2 [h.zero.2]
  rw [inv_smul_smul₀ h.zero.1]

theorem Lowest.same {u v : SpinVec n} (h : Lowest t u) (h' : Lowest t v) (ht : 0 ≤ t) :
    normalize u = normalize v := by
  rcases ht.eq_or_lt with rfl | hp
  · rw [h.normalize_zero, h'.normalize_zero]
  have hg := inv_pos.mpr hp
  have hu : Ground (box n t⁻¹) u := (lowest_iff hg _).mp (by rwa [inv_inv])
  have hv : Ground (box n t⁻¹) v := (lowest_iff hg _).mp (by rwa [inv_inv])
  obtain ⟨z,hz,he⟩ := box_unique hg.le hu hv
  have hn : z ≠ 0 := fun he => by simp [he] at hz
  have e : v = z • u := he
  rw [e,normalize,normalize,map_smul,smul_apply,smul_smul,mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ hn,mul_one]

def branch (n : ℕ) (t : ℝ) := normalize (exists_lowest n t).choose

theorem branch_eq {u : SpinVec n} (ht : 0 ≤ t) (h : Lowest t u) : branch n t = normalize u :=
  (exists_lowest n t).choose_spec.same h ht

@[simp] theorem branch_zero (n : ℕ) : branch n 0 = 1 :=
  (exists_lowest n 0).choose_spec.normalize_zero

theorem branch_vac (n : ℕ) (ht : 0 ≤ t) : branch n t 0 = 1 :=
  (exists_lowest n t).choose_spec.normalize_vac ht

theorem continuous_branch (n : ℕ) (T : ℝ) :
    ContinuousOn (branch n) (Set.Icc 0 T) := by
  let f (p : ℝ × SpinVec n) := normalize p.2
  have hf : ContinuousOn f (minimizing n T) := by
    have hc : Continuous (fun p : ℝ × SpinVec n => encode p.2) :=
      continuous_encode.comp continuous_snd
    exact ((continuous_coeff 0 |>.comp hc).continuousOn.inv₀
        (fun p (hp : p ∈ minimizing n T) => hp.2.nonzero hp.1.1)).smul hc.continuousOn
  apply continuousOn_iff_isClosed.mpr
  intro s hs
  obtain ⟨A,hA,ha⟩ := continuousOn_iff_isClosed.mp hf s hs
  have hk : IsCompact (f ⁻¹' s ∩ minimizing n T) := by
    rw [ha]
    exact (compact_minimizing n T).inter_left hA
  refine ⟨_,(hk.image continuous_fst).isClosed,?_⟩
  ext t
  constructor
  · rintro ⟨ht,hi⟩
    exact ⟨⟨(t,(exists_lowest n t).choose),⟨ht,hi,(exists_lowest n t).choose_spec⟩,rfl⟩,hi⟩
  · rintro ⟨⟨⟨t,u⟩,⟨h₁,h₂,h₃⟩,rfl⟩,h₄⟩
    refine ⟨?_,h₄⟩
    change branch n t ∈ s
    rw [branch_eq h₂.1 h₃]
    exact h₁

theorem branch_ground (hg : 0 < g) {u : SpinVec n} (hu : Ground (box n g) u) :
    branch n g⁻¹ = normalize u :=
  branch_eq (inv_pos.mpr hg).le ((lowest_iff hg u).mpr hu)

end Bilayer.Triplet
