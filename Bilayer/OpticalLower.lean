module

public import Bilayer.FiniteBound

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-!
# Optical bound, in the order of limits of the specification

The trial cutoff is removed at fixed probe size after taking a bulk
accumulation point. Only the ratio of the overlap to window size enters
the next limit. The remainder is O(1−cos p) at fixed positive frequency.
-/

variable {ω : State} {a : Bool} {ν p s t r : ℝ} {m : ℕ}

theorem probe_bound (hω : Bulk g ω) (hν : 0 < ν) (hp : 0 < p) (hp' : 0 ≤ Real.sin p)
    (hr : ProbeLimit g ω (axis a) ν p m r) (hs : 0 ≤ s) :
    4*s*Real.sin p*((common (square m) (unit a)).card * bragg ω) ≤
      rhs g ν p s 0 (square m).card (common (square m) (unit a)).card r := by
  obtain ⟨N,ψ,h⟩ := hω
  let S := spanSet (square m) (unit a)
  let M : ℝ := (common (square m) (unit a)).card
  let A : ℝ := (square m).card
  let f := fun x : ℝ => 4*s*Real.sin p*(M * (bragg ω - x^4))
  let z := fun x : ℝ => rhs g ν p s x A M r
  have hl : Continuous f := by dsimp only [f]; fun_prop
  have hz : Continuous z := by dsimp only [z,rhs]; fun_prop
  have hf : f 0 = 4*s*Real.sin p*(M*bragg ω) := by simp [f]
  rw [← hf]
  apply le_of_tendsto_of_tendsto
    ((hl.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
    ((hz.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 0 < x at hx
  have hc : Continuous (rhs g ν p s x A M) := by unfold rhs; fun_prop
  apply ge_of_tendsto ((hc.tendsto r).comp (hr N ψ h))
  filter_upwards [h.2.1.eventually (eventually_gt_atTop 0),eventually_inj h S,
    auxiliary h S (show 0 < x^4 by positivity)] with k hn hi hw
  obtain ⟨w,ha,hm,he,hc'⟩ := hw
  exact finite_bound hn (h.1 k).1 (h.1 k).ground hi ha hm he hc' hs hp hp' hν hx

private theorem normalize {A M b : ℝ} (hA : 0 < A) (hν : 0 < ν) (hp : 0 < p)
    (h : 4*(t*p)*Real.sin p*(M*b) ≤ rhs g ν p (t*p) 0 A M r) :
    4*t*Real.sinc p*(M/A)*b ≤
      4*r + t^2/4 + (t^2/ν^2)*(g+4)*(1-M/A*Real.cos p) := by
  rw [Real.sinc_of_ne_zero hp.ne']
  apply (mul_le_mul_iff_right₀ (show 0 < A*p^2 by positivity)).mp
  convert h using 1
  · field_simp
  · unfold rhs
    field_simp
    ring

theorem window_bound (hω : Bulk g ω) (hν : 0 < ν) (hp : 0 < p) (hp' : 0 ≤ Real.sin p)
    (hr : PlaneLimit g ω (axis a) ν p r) (ht : 0 ≤ t) :
    4*t*Real.sinc p*bragg ω ≤
      4*r + t^2/4 + (t^2/ν^2)*(g+4)*(1-Real.cos p) := by
  obtain ⟨y,hy,hy'⟩ := hr
  let f := fun m => ((common (square m) (unit a)).card : ℝ) / (square m).card
  have hf : Tendsto f atTop (𝓝 1) := common_ratio _
  have h₁ := (hf.const_mul (4*t*Real.sinc p)).mul_const (bragg ω)
  have h₂ := ((hy'.const_mul 4).add_const (t^2/4)).add
    (((hf.mul_const (Real.cos p)).const_sub 1).const_mul (t^2/ν^2*(g+4)))
  rw [mul_one] at h₁
  rw [one_mul] at h₂
  refine le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun m => ?_)
  exact normalize (by exact_mod_cast card_pos.mpr (square_nonempty m) :
      0 < ((square m).card : ℝ)) hν hp
    (probe_bound hω hν hp hp' (hy m) (mul_nonneg ht hp.le))

theorem long_bound (hω : Bulk g ω) (hν : 0 < ν)
    (hr : LongLimit g ω (axis a) ν r) (ht : 0 ≤ t) :
    4*t*bragg ω ≤ 4*r + t^2/4 := by
  obtain ⟨y,hy,hy'⟩ := hr
  have hs : Tendsto Real.sinc (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.sinc_zero] using (Real.continuous_sinc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have hc : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.cos_zero] using (Real.continuous_cos.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have h₁ := (hs.const_mul (4*t)).mul_const (bragg ω)
  have h₂ := ((hy'.const_mul 4).add_const (t^2/4)).add
    ((hc.const_sub 1).const_mul (t^2/ν^2*(g+4)))
  rw [mul_one] at h₁
  rw [sub_self,mul_zero,add_zero] at h₂
  apply le_of_tendsto_of_tendsto h₁ h₂
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds Real.pi_pos)] with p hp hpi
  exact window_bound hω hν hp (Real.sin_nonneg_of_nonneg_of_le_pi
    (le_of_lt hp) hpi) (hy p hp) ht

theorem lower (hω : Bulk g ω) (hr : Optical g ω (axis a) r) :
    4 * bragg ω ^ 2 ≤ r := by
  obtain ⟨z,hz,ht,_⟩ := hr
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have he := long_bound hω hν (hz ν hν)
    (mul_nonneg (by norm_num : (0:ℝ)≤8) (bragg_nonneg hω))
  linarith only [he]

theorem all_axes (hω : Bulk g ω) (a : Bool) :
    ∃ D, Optical g ω (axis a) D ∧ 4 * bragg ω ^ 2 ≤ D := by
  obtain ⟨D,_,hD⟩ := optical_exists hω (axis a)
  exact ⟨D,hD,lower hω hD⟩

theorem drude : Target.Drude :=
  fun _ _ _ _ hω => all_axes hω

end Bilayer.Response
