module

public import Bilayer.Cluster.Gram

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # The invariant two-colour tensor in the real Bell basis -/

def metric (i j : R) : Poly R :=
  ∑ a ∈ colors, (pol a : ℂ) • (tile i a * tile j a)

def tracePair (i j : R) : Op R :=
  ∑ a ∈ colors, (pol a : ℂ) • (slice j a ∘ₗ slice i a)

variable {a b : Color} {i j k : R} {x y : Poly R} {M : Finset R}

theorem metric_swap (i j : R) : metric i j = metric j i := by
  simp only [metric,mul_comm]

theorem trace_eq (i j : R) (x : Poly R) :
    tracePair i j x = ∑ a ∈ colors, (pol a : ℂ) • slice j a (slice i a x) := by
  simp only [tracePair,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply]

theorem form_trace (i j : R) (x y : Poly R) :
    form (metric i j * x) y = form x (tracePair i j y) := by
  rw [metric,trace_eq,sum_mul,form_sum_left,form_sum_right]
  refine sum_congr rfl fun a ha => ?_
  rw [smul_mul_assoc,mul_assoc,form_smul_left,form_smul_right,
      form_tile_adjoint i (mem_colors.mp ha),form_tile_adjoint j (mem_colors.mp ha)]
  simp

theorem trace_swap (i j : R) (x : Poly R) : tracePair i j x = tracePair j i x := by
  ext k
  rw [← form_erase (tracePair _ _ _) k,← form_erase (tracePair j _ _) k,
    ← form_trace,← form_trace,metric_swap]

theorem clear_tile (h : i ≠ j) (a : Color) : Clear i (tile j a) := by
  rw [Clear,tile,hit_ket]; simp [point,h]

theorem clear_trace (i j : R) (x : Poly R) : Clear j (tracePair i j x) := by
  rw [Clear,trace_eq,map_sum]
  exact sum_eq_zero fun a _ => by rw [map_smul,clear_slice,smul_zero]

theorem lies_trace (hx : Lies M x) (i j : R) :
    Lies ((M.erase i).erase j) (tracePair i j x) := by
  rw [trace_eq]
  exact Lies.sum _ _ fun a _ => (lies_slice (lies_slice hx _ _) _ _).smul _

theorem lies_metric (i j : R) : Lies {i,j} (metric i j) := by
  unfold metric
  refine Lies.sum _ _ fun a ha => ?_
  have hn := mem_colors.mp ha
  simpa using ((lies_tile i hn).mul (lies_tile j hn)).smul (pol a:ℂ)

theorem trace_tiles (h : i ≠ j) (hx : Clear i x) (hy : Clear j x) (ha : a ≠ 0) (hb : b ≠ 0) :
    tracePair i j (tile i a * tile j b * x) = if a = b then (pol a:ℂ) • x else 0 := by
  rw [mul_assoc,trace_eq,sum_eq_single_of_mem a (mem_colors.mpr ha)]
  · rw [slice_tile i a ha ((clear_tile h b).mul hx),ite_eq_left rfl, slice_tile j a hb hy]
    by_cases e : a = b
    · simp [e]
    simp [e,Ne.symm e]
  intro c _ hc
  rw [slice_tile i c ha ((clear_tile h b).mul hx),ite_eq_right (Ne.symm hc),map_zero,smul_zero]

theorem trace_metric (h : i ≠ j) (hx : Clear i x) (hy : Clear j x) :
    tracePair i j (metric i j * x) = (3:ℂ) • x := by
  rw [metric,sum_mul,map_sum]
  calc
    _ = ∑ _a ∈ colors, x := by
      refine sum_congr rfl fun a ha => ?_
      have hn := mem_colors.mp ha
      rw [smul_mul_assoc,map_smul, trace_tiles h hx hy hn hn,ite_eq_left rfl,
        smul_smul,sq_pol,one_smul]
    _ = _ := by simp [← Nat.cast_smul_eq_nsmul ℂ]

theorem metric_sq (h : i ≠ j) (hx : Clear i x) (hy : Clear j x) :
    amp (metric i j * x)^2 = 3 * amp x^2 := by
  rw [amp_sq_eq,form_trace,trace_metric h hx hy,form_smul_right,← Complex.ofReal_ofNat,
    Complex.re_ofReal_mul,amp_sq_eq]

theorem amp_metric (h : i ≠ j) : amp (metric i j) = Real.sqrt 3 := by
  have he := metric_sq h (clear_one _) (clear_one _)
  rw [mul_one,← ket_zero,amp_ket] at he
  rw [← Real.sqrt_sq (amp_nonneg _),he]; norm_num

theorem trace_prod (h : i ≠ j) (hj : Clear j x) (hi : Clear i y) :
    tracePair i j (x*y) =
       ∑ a ∈ colors, (pol a : ℂ) • (slice i a x * slice j a y) := by
  have hm (k : R) (a : Color) (u v : Poly R) (hv : Clear k v) (ha : a ≠ 0) :
      slice k a (u*v) = slice k a u * v := by
    have eq : hit k (u*v) = hit k u * v := by rw [hit_mul,hv,mul_zero,add_zero]
    rw [hit_tiles,hit_tiles,sum_mul] at eq
    have hs := congrArg (slice k a) eq
    rw [map_sum,map_sum,sum_eq_single_of_mem a (mem_colors.mpr ha),
      sum_eq_single_of_mem a (mem_colors.mpr ha)] at hs
    · rw [mul_assoc,slice_tile k a ha (clear_slice _ _ _),
        slice_tile k a ha ((clear_slice _ _ _).mul hv),ite_eq_left rfl,ite_eq_left rfl] at hs
      exact hs
    · intro b hb he
      rw [mul_assoc,slice_tile k a (mem_colors.mp hb) ((clear_slice _ _ _).mul hv),ite_eq_right he]
    intro b hb he
    rw [slice_tile k a (mem_colors.mp hb) (clear_slice _ _ _),ite_eq_right he]
  rw [trace_eq]
  refine sum_congr rfl fun a ha => ?_
  have h' : Clear j (slice i a x) := by
    unfold Clear
    ext k
    by_cases he : k j = 0
    · simp [hit_apply,he]
    have he' : x (update k i a) = 0 := by
      by_contra hn
      simpa [h.symm,he] using hj.coeff hn
    simp [slice_apply,hit_apply,he']
  rw [hm i a x y hi (mem_colors.mp ha),mul_comm _ y,hm j a y _ h' (mem_colors.mp ha),mul_comm]

end Bilayer.Triplet.Cluster
