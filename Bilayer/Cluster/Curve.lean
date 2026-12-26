module

public import Bilayer.Cluster.Reference

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Parameterising the reference curve up to the decoupled rung limit -/

def scale (g u : ℝ) := (g - 1/2 + (7/2)*credit u)*u
def denom (u : ℝ) := 1 + (1/2-(7/2)*credit u)*u
def pathT (u : ℝ) := u/denom u

variable {U g : ℝ}

theorem denom_pos (hu : u ∈ Set.Icc (0:ℝ) (1/4)) : 1 ≤ denom u := by
  apply le_add_of_nonneg_right
  exact mul_nonneg (by unfold credit; linarith [hu.2]) hu.1

theorem pathT_maps (hU : U ≤ 1/4) :
    Set.MapsTo pathT (Set.Icc 0 U) (Set.Icc 0 1) := by
  intro v hv
  have h := denom_pos (show v ∈ Set.Icc (0:ℝ) (1/4) from ⟨hv.1,hv.2.trans hU⟩)
  have hp : 0 < denom v := by linarith
  exact ⟨div_nonneg hv.1 hp.le,(div_le_iff₀ hp).mpr (by linarith [hv.2])⟩

theorem scale_exists (hg : 0 < g) (hU : 0 ≤ U) (h : 1 ≤ scale g U) :
    ∃ u ∈ Set.Ioc (0:ℝ) U, pathT u = g⁻¹ ∧ scale g u = 1 := by
  have hc : Continuous (scale g) := by unfold scale credit; fun_prop
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hU hc.continuousOn
    (show 1 ∈ Set.Icc (scale g 0) (scale g U) from ⟨by simp [scale],h⟩)
  have hu' : 0 < u := hu.1.lt_of_ne fun h₀ => by rw [← h₀] at he; norm_num [scale] at he
  refine ⟨u,⟨hu',hu.2⟩,?_,he⟩
  rw [pathT,show denom u = g*u by unfold denom; unfold scale at he; linarith]
  field_simp

theorem scale_earlier (hu : u ∈ Set.Ioc (0:ℝ) U)
    (h : scale g u = 1) {v : ℝ} (hv : v ∈ Set.Ioc (0:ℝ) u) :
    ∃ g' ≥ g, pathT v = g'⁻¹ ∧ scale g' v = 1 := by
  have hv' := hv.1
  have hu' := hu.1
  have he : g = u⁻¹ + 1/2 - (7/2)*credit u := by
    unfold scale at h
    apply (mul_right_cancel₀ hu'.ne')
    rw [sub_mul,add_mul,inv_mul_cancel₀ hu'.ne']
    linarith
  refine ⟨denom v/v,?_,by simp [pathT],?_⟩
  · have hvu := one_div_le_one_div_of_le hv' hv.2
    have h₁ : denom v/v = v⁻¹ + 1/2 - (7/2)*credit v := by unfold denom; field_simp; ring
    rw [he,h₁]
    unfold credit
    rw [one_div,one_div] at hvu
    linarith [hv.2]
  rw [scale,add_mul,sub_mul,div_mul_cancel₀ _ hv'.ne']
  unfold denom
  ring

theorem continuous_total {R : Type} [Fintype R] [DecidableEq R] :
    Continuous (total (R := R)) := by
  unfold total amp
  refine continuous_finsetSum _ fun M _ => Continuous.sqrt ?_
  refine continuous_finsetSum _ fun k _ => ?_
  by_cases hk : occ k = M
  · simp only [slab_apply,hk,↓reduceIte]
    exact (continuous_coeff k).norm.pow _
  simp only [slab_apply,hk,↓reduceIte]; fun_prop

theorem radius_continuous (z : ℝ) (n : ℕ) (hU : U ≤ 1/4) :
    ContinuousOn (fun s => radius z s n (pathT s)) (Set.Icc 0 U) := by
  have hm := pathT_maps hU
  have hc : Continuous denom := by unfold denom credit; fun_prop
  have ht : ContinuousOn pathT (Set.Icc 0 U) := continuousOn_id.div hc.continuousOn (fun s hs =>
    by linarith [denom_pos (show s ∈ Set.Icc (0:ℝ) (1/4) from ⟨hs.1,hs.2.trans hU⟩)])
  exact continuous_total.comp_continuousOn (((continuous_activity 0).comp_continuousOn
    ((scaled_continuous z n 1).comp ht hm)).add
      (((continuous_hit 0).comp (continuous_source z n)).continuousOn))

@[simp] theorem radius_zero (z : ℝ) (n : ℕ) : radius z 0 n (pathT 0) = 0 := by
  simp [radius,deviation,source,deposit,pathT,activity]

end Bilayer.Triplet.Cluster
