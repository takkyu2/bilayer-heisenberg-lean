module

public import Bilayer.Probe

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Ward/Growth.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

open Pauli.Patch

variable {ω : State} {g₀ : ℝ}

def amplitude (α : ℝ × ℝ) : ℝ := |α.1| + |α.2|

theorem displacement_bound (α : ℝ × ℝ) (b : Bool) {n : ℕ} (x : Vertex n) :
    |displacement α b x.val| ≤ amplitude α * ((n:ℝ)+1) := by
  rcases x with ⟨⟨⟨r,s⟩,c⟩,hx⟩
  have hr : |(r:ℝ)| ≤ (n:ℝ) := by exact_mod_cast hx.1
  have hs : |(s:ℝ)| ≤ (n:ℝ) := by exact_mod_cast hx.2
  change |displacement α b ((r,s),c)| ≤ _
  simp only [displacement, phase, Prod.fst_zero, Prod.snd_zero, Int.cast_zero,
    mul_zero, zero_add, sub_zero, amplitude, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hr.trans (by linarith)) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hs.trans (by linarith)) (abs_nonneg _))

theorem vertex_card_real (k : ℕ) :
    (Fintype.card (Vertex (2*k+1)) : ℝ) ≤ 32 * ((k:ℝ)+1)^2 := by
  have h : (Fintype.card (Vertex (2*k+1)) : ℝ) ≤ 2 * (2*(2*(k:ℝ)+1)+1)^2 := by
    exact_mod_cast vertex_card (2*k+1)
  apply h.trans
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem localKernel_odd_bound (hω : Bulk g₀ ω) (k : ℕ) (b : Bool) (x : Vertex (2*k+1)) :
    |localKernel g₀ ω (2*k+1) b x| ≤ (20 * exchangeBound g₀ * ((k:ℝ)+1))^(2*k+1) := by
  convert localKernel_bound hω _ b x using 2
  push_cast
  ring

theorem absorb_powers (k : ℕ) : ((k:ℝ)+1)^5 ≤ 8^(2*k) := by
  have hk : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k))
  apply (pow_le_pow_left₀ (by positivity) hk 5).trans
  rw [← pow_mul, show (8:ℝ) = 2^3 from by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem weighted_growth (hω : Bulk g₀ ω) {K : ℝ} (hK : 0 ≤ K)
    (f : ∀ k : ℕ, Bool → Vertex (2*k+1) → ℝ)
    (hf : ∀ k b x, |f k b x| ≤ K * ((k:ℝ)+1)^2) :
    Growth (fun k => ∑ b : Bool, ∑ x : Vertex (2*k+1),
      f k b x * localKernel g₀ ω (2*k+1) b x) := by
  have hs := exchangeBound_pos g₀
  refine ⟨1280 * exchangeBound g₀ * K, 160 * exchangeBound g₀, by positivity, by positivity, fun k => ?_⟩
  let T := K * ((k:ℝ)+1)^2 * (20 * exchangeBound g₀ * ((k:ℝ)+1))^(2*k+1)
  have hT : 0 ≤ T := by unfold T; positivity
  calc
    _ ≤ ∑ _b : Bool, ∑ _x : Vertex (2*k+1), T := by
      refine sum_le_sum fun b _ => sum_le_sum fun x _ => ?_
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (hf k b x) (localKernel_odd_bound hω k b x) (abs_nonneg _)
        (by positivity)
    _ = 2 * ((Fintype.card (Vertex (2*k+1)) : ℝ) * T) := by
      simp only [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat]
    _ ≤ 2 * (32 * ((k:ℝ)+1)^2 * T) := by gcongr; exact vertex_card_real k
    _ = (1280 * exchangeBound g₀ * K) * ((k:ℝ)+1)^5 * (20 * exchangeBound g₀ * ((k:ℝ)+1))^(2*k) := by
      unfold T
      rw [pow_succ]
      ring
    _ ≤ (1280 * exchangeBound g₀ * K) * 8^(2*k) * (20 * exchangeBound g₀ * ((k:ℝ)+1))^(2*k) := by gcongr; exact absorb_powers k
    _ = _ := by rw [mul_assoc, ← mul_pow]; congr 2; ring

theorem probe_growth (hω : Bulk g₀ ω) (α : ℝ × ℝ) (p : ℝ) (m : ℕ) :
    Growth (probeMoment g₀ ω α p m) := by
  let f := fun (k : ℕ) (b : Bool) (x : Vertex (2*k+1)) =>
    overlap m x.val.1 * Real.cos (p * displacement α b x.val) / (4*p^2)
  have he : probeMoment g₀ ω α p m = fun k => ∑ b, ∑ x, f k b x * localKernel g₀ ω (2*k+1) b x := by
    funext k
    simp only [probeMoment, f, sum_div, div_mul_eq_mul_div, mul_assoc]
  rw [he]
  apply weighted_growth hω (K := 1 / (4*p^2)) (by positivity) f
  intro k b x
  unfold f
  rw [abs_div, abs_mul, abs_of_nonneg (overlap_nonneg _ _),
    abs_of_nonneg (by positivity : 0 ≤ 4*p^2)]
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (overlap_nonneg _ _)
    (Real.abs_cos_le_one _)).trans (overlap_le _ _)) (by positivity)

theorem plane_growth (hω : Bulk g₀ ω) (α : ℝ × ℝ) (p : ℝ) :
    Growth (planeMoment g₀ ω α p) := by
  let f := fun (k : ℕ) (b : Bool) (x : Vertex (2*k+1)) =>
    Real.cos (p * displacement α b x.val) / (4*p^2)
  have he : planeMoment g₀ ω α p = fun k => ∑ b, ∑ x, f k b x * localKernel g₀ ω (2*k+1) b x := by
    funext k
    simp only [planeMoment, f, sum_div, div_mul_eq_mul_div]
  rw [he]
  apply weighted_growth hω (K := 1 / (4*p^2)) (by positivity) f
  intro k b x
  unfold f
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 4*p^2)]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity : 0 ≤ 4*p^2)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))

theorem long_growth (hω : Bulk g₀ ω) (α : ℝ × ℝ) : Growth (longMoment g₀ ω α) := by
  let f := fun (k : ℕ) (b : Bool) (x : Vertex (2*k+1)) => -(displacement α b x.val)^2 / 2 / 4
  have he : longMoment g₀ ω α = fun k => ∑ b, ∑ x, f k b x * localKernel g₀ ω (2*k+1) b x := by
    funext k
    simp only [longMoment, f, sum_div, div_mul_eq_mul_div]
  rw [he]
  apply weighted_growth hω (K := (amplitude α)^2 / 2) (by positivity) f
  intro k b x
  unfold f
  rw [abs_div, abs_div, abs_neg, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  apply le_trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (displacement_bound α b x) 2) (by norm_num : (0:ℝ)≤2))
    (by norm_num : (0:ℝ)≤4))
  push_cast
  exact le_of_eq (by ring)

end Bilayer.Ward

/- Adapted for weighted bilayers from HoneycombLean/Ward/Existence.lean (Apache-2.0). -/


open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace Bilayer.Ward

variable {ω : State} {g₀ : ℝ}

theorem probe_represents (hω : Bulk g₀ ω) (α : ℝ × ℝ) (p : ℝ) (m : ℕ) :
    ∃ f : ℝ → ℝ, Represents (probeMoment g₀ ω α p m) f ∧
      ∀ ν : ℝ, 0 < ν → ProbeLimit g₀ ω α ν p m (f ν) := by
  have hg := probe_growth hω α p m
  obtain ⟨P,u,hu⟩ := hω
  obtain ⟨f,hf,_⟩ := represents_limit
    (Eventually.of_forall (fun i => response_represents (hu.1 i).ground α p m))
    (probeMoment_tendsto hu α p m) hg
  refine ⟨f,hf,fun ν hν T v hv => ?_⟩
  exact tendsto_of_moments
    (Eventually.of_forall (fun i => (response_represents (hv.1 i).ground α p m).1))
    (probeMoment_tendsto hv α p m) hg hf.1 hν

theorem plane_represents (hω : Bulk g₀ ω) (α : ℝ × ℝ) (p : ℝ) :
    ∃ f : ℝ → ℝ, Represents (planeMoment g₀ ω α p) f ∧
      ∀ ν : ℝ, 0 < ν → PlaneLimit g₀ ω α ν p (f ν) := by
  choose g hg ht using probe_represents hω α p
  obtain ⟨f,hf,hf'⟩ := represents_limit (Eventually.of_forall hg)
    (planeMoment_tendsto g₀ ω α p) (plane_growth hω α p)
  exact ⟨f,hf,fun ν hν => ⟨fun m => g m ν, fun m => ht m ν hν, hf' ν hν⟩⟩

theorem long_represents (hω : Bulk g₀ ω) (α : ℝ × ℝ) :
    ∃ f : ℝ → ℝ, Represents (longMoment g₀ ω α) f ∧
      ∀ ν : ℝ, 0 < ν → LongLimit g₀ ω α ν (f ν) := by
  choose g hg ht using plane_represents hω α
  obtain ⟨f,hf,hf'⟩ := represents_limit (Eventually.of_forall hg)
    (longMoment_tendsto hω α) (long_growth hω α)
  exact ⟨f,hf,fun ν hν => ⟨fun p => g p ν, fun p _ => ht p ν hν, hf' ν hν⟩⟩

theorem optical_exists (hω : Bulk g₀ ω) (α : ℝ × ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ Optical g₀ ω α D := by
  obtain ⟨f,hf,hl⟩ := long_represents hω α
  obtain ⟨D,hD,ht,hμ⟩ := hf.decompose
  exact ⟨D,hD,f,hl,ht,hμ⟩

end Bilayer.Ward
