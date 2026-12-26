module

public import Bilayer.Interior.Cross

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Function Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M N S : Finset R}
variable {z u : ℝ}

theorem tangent {t a : ℝ} (ht : 0 ≤ t) (he : t ≤ Real.sqrt 3 * a) :
    7/9*t^2+a^2/3 ≤ (61/100*t+Real.sqrt 3/3*a)^2 := by
  have h := mul_le_mul_of_nonneg_right he ht
  rw [add_sq,mul_pow (Real.sqrt 3/3),div_pow,Real.sq_sqrt (by norm_num)]
  linarith only [h,sq_nonneg t]

theorem pure_bound
    (h : i ≠ j) (hm : Lies M x) (hn : Lies N y) (hs : Lies S v)
    (hi : i ∈ S) (hj : j ∈ S) (hx : Filled i x) (hy : Filled j y)
    (h₀ : Clear j x) (h₁ : Clear i y)
    (hx' : Isotropic x) (hy' : Isotropic y) (hxM : i ∈ M) (hyN : j ∈ N) (hm' : j ∉ M) (hn' : i ∉ N) :
    total (mix i j x y v) ≤ total x * total y *
      (61/100*total (tracePair i j v) + Real.sqrt 3/3*total v) := by
  have hn₀ : 0 ≤ total x * total y *
      (61/100*total (tracePair i j v) + Real.sqrt 3/3*total v) := by
    have := total_nonneg x
    have := total_nonneg y
    have := total_nonneg v
    have := total_nonneg (tracePair i j v)
    positivity
  by_cases hd : Disjoint M N
  · have hd₀ := (hm.mul hn).mul (lies_trace hs i j)
    have hd₁ := supports hm hn hm' hn'
    by_cases ht : Disjoint (M.erase i ∪ N.erase j) S
    · have he : M ∪ N ∪ (S.erase i).erase j = M.erase i ∪ N.erase j ∪ S := by
        ext k
        by_cases e : k = i
        · simp [e,hxM,hi]
        by_cases f : k = j
        · simp [f,hyN,hj]
        simp [e,f]
      rw [he] at hd₀
      have hw : Lies (M.erase i ∪ N.erase j ∪ S) (mix i j x y v) := by
        rw [mix,sub_eq_add_neg,← neg_one_smul ℂ (tracePair i j (x*y)*v)]
        exact hd₀.add ((hd₁.mul hs).smul _)
      apply le_of_sq_le_sq _ hn₀
      rw [hw.total,identity h hm hn hs hi hj hx hy h₀ h₁ hd ht hx' hy' hm' hn',
        hm.total,hn.total,hs.total,(lies_trace hs i j).total,mul_pow (amp x * amp y)]
      exact mul_le_mul_of_nonneg_left
        (tangent (amp_nonneg _) (amp_trace h v)) (sq_nonneg _)
    have hc : ¬ Disjoint (M ∪ N) ((S.erase i).erase j) := by
      intro p
      apply ht
      refine disjoint_left.mpr ?_
      intro k hk hk'
      by_cases e : k = i
      · simp [e,hn'] at hk
      by_cases f : k = j
      · simp [f,hm'] at hk
      exact disjoint_left.mp p (show k ∈ M ∪ N by simpa [e,f] using hk)
        (by simp [e,f,hk'])
    simp only [mix,(hm.mul hn).mul_zero (lies_trace hs i j) hc,
      hd₁.mul_zero hs ht,sub_zero,total_zero]
    exact hn₀
  simp only [mix,hm.mul_zero hn hd,map_zero,zero_mul,sub_zero,total_zero]
  exact hn₀

end Bilayer.Triplet.Cluster.Interior
