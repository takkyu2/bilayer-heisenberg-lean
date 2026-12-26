module

public import Bilayer.Cluster.Exchange

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Support preservation and the exact scattering norm -/

variable {z : ℝ} {i j : R} {x y : Poly R} {M N : Finset R}

theorem Lies.filled (hx : Lies M x) (hi : i ∈ M) : Filled i x := by
  unfold Filled; ext k
  by_cases hk : x k = 0
  · simp [hit_apply,hk]
  rw [hit_apply,hx k hk,ite_eq_left hi]

theorem Lies.clear (hx : Lies M x) (hi : i ∉ M) : Clear i x := by
  unfold Clear; ext k
  by_cases hk : x k = 0
  · simp [hit_apply,hk]
  rw [hit_apply,hx k hk,ite_eq_right hi]; rfl

theorem Lies.sub (h : Lies M x) (h' : Lies M y) : Lies M (x-y) := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1))

theorem filled_slab (hi : Filled i x) (M : Finset R) : Filled i (slab M x) := by
  unfold Filled at *
  have he : hit i (slab M x) = slab M (hit i x) := by
    ext k
    simp only [slab_apply,hit_apply]
    split_ifs <;> rfl
  rw [he,hi]

theorem clear_slab (hi : Clear i x) (M : Finset R) : Clear i (slab M x) := by
  unfold Clear at *
  have he : hit i (slab M x) = slab M (hit i x) := by
    ext k
    simp only [slab_apply,hit_apply]
    split_ifs <;> rfl
  rw [he,hi,map_zero]

theorem lies_scatt (hx : Lies M x) (hi : Filled i x) (hj : Filled j x) :
    Lies M (scatt i j x) := by
  by_cases he : x = 0
  · rw [he,map_zero]; exact lies_zero _
  have h₁ : i ∈ M := by
    by_contra hn
    exact he ((show hit i x = x from hi).symm.trans (hx.clear hn))
  have h₂ : j ∈ M := by
    by_contra hn
    exact he ((show hit j x = x from hj).symm.trans (hx.clear hn))
  rw [scatt_apply]
  refine Lies.sub ?_ ?_
  · intro k hk
    have hm := hx _ (show x (changeKey (Equiv.swap i j) k) ≠ 0 from hk)
    ext l
    have hu := congrArg (fun s : Finset R => Equiv.swap i j l ∈ s) hm
    simp only [mem_occ,key_at,Equiv.swap_apply_self] at hu
    by_cases hl : l = i
    · subst l; simpa [h₁,h₂] using hu
    by_cases hl' : l = j
    · subst l; simpa [h₁,h₂] using hu
    rw [Equiv.swap_apply_of_ne_of_ne hl hl'] at hu
    simpa using hu
  have hm : {i,j} ∪ (M.erase i).erase j = M := by
    ext l
    by_cases hl : l = i
    · simp [hl,h₁]
    by_cases hl' : l = j
    · simp [hl',h₂]
    simp [hl,hl']
  exact hm ▸ (lies_metric i j).mul (lies_trace hx i j)

theorem scatt_sq (h : i ≠ j) (x : Poly R) :
    amp (scatt i j x)^2 = amp x^2 + amp (tracePair i j x)^2 := by
  have he := scatter_sq h (pull (Equiv.swap i j) x)
  rw [trace_trade h,amp_pull] at he
  exact he

theorem amp_scatt (h : i ≠ j) (x : Poly R) : amp (scatt i j x) ≤ 2 * amp x := by
  have ht := pow_le_pow_left₀ (amp_nonneg _) (amp_trace h x) 2
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at ht
  nlinarith [scatt_sq h x,amp_nonneg x]

theorem scatt_filled (_hi : Filled i x) (hj : Filled j x) : Filled i (scatt i j x) := by
  have he : Filled i (metric i j) := (lies_metric i j).filled (by simp)
  have hf : Filled i (pull (Equiv.swap i j) x) := by
    have hp := pull_hit (Equiv.swap i j) j x
    rw [hj,Equiv.swap_apply_right] at hp
    exact hp.symm
  exact hf.sub (he.mul _)

theorem pair_hit (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    hit i (pairOp z i j x) = (1/2:ℂ) • scatt i j x := by
  have ht : Clear i (tracePair i j x) := by rw [trace_swap]; exact clear_trace _ _ _
  rw [pair_scatter hz h hi hj,map_sub,map_smul,map_smul,scatt_filled hi hj,ht,smul_zero,sub_zero]

theorem pair_return (hz : 0 < z) (h : i ≠ j) (hi : Filled i x) (hj : Filled j x) :
    away i (pairOp z i j x) = (-1/(2*(z:ℂ)^2)) • tracePair i j x := by
  rw [away_eq,pair_hit hz h hi hj,pair_scatter hz h hi hj,sub_right_comm,sub_self,
    zero_sub,neg_div,neg_smul]

end Bilayer.Triplet.Cluster
