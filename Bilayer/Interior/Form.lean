module

public import Bilayer.Marker.Both

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Function Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M N S : Finset R}
variable {z u : ℝ}

theorem inserted {a b : Color} (hi : i ∈ S) (hj : j ∈ S) (hv : Lies S v)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Lies S (tile i a * tile j b * tracePair i j v) := by
  have he : (({i} : Finset R) ∪ {j}) ∪ (S.erase i).erase j = S := by
    ext k
    by_cases h : k = i
    · simp [h,hi]
    by_cases h' : k = j <;> simp [h,h',hj]
  simpa only [he] using ((lies_tile i ha).mul (lies_tile j hb)).mul (lies_trace hv i j)

theorem overlap {a b c : Color}
    (hm : Lies M x) (hn : Lies N y) (hs : Lies S v)
    (hi : i ∈ S) (hj : j ∈ S)
    (hd : Disjoint M N) (ht : Disjoint (M.erase i ∪ N.erase j) S)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    form (tile i a * slice i a x * (tile j b * slice j b y) * tracePair i j v)
      (slice i c x * slice j c y * v) =
    form (slice i a x) (slice i c x) * form (slice j b y) (slice j c y) *
      form (tile i a * tile j b * tracePair i j v) v := by
  rw [show tile i a * slice i a x * (tile j b * slice j b y) * tracePair i j v =
      (slice i a x * slice j b y) * (tile i a * tile j b * tracePair i j v) by ring,
      form_mul ((lies_slice hm i _).mul (lies_slice hn j _))
        (inserted hi hj hs ha hb) ((lies_slice hm i _).mul (lies_slice hn j _)) hs ht,
      form_mul (lies_slice hm i _) (lies_slice hn j _) (lies_slice hm i _)
        (lies_slice hn j _) (hd.mono (erase_subset _ _) (erase_subset _ _))]

theorem channel {c : Color}
    (hm : Lies M x) (hn : Lies N y) (hs : Lies S v)
    (hi : i ∈ S) (hj : j ∈ S) (hx : Filled i x) (hy : Filled j y)
    (hd : Disjoint M N) (ht : Disjoint (M.erase i ∪ N.erase j) S)
    (hx' : Isotropic x) (hy' : Isotropic y) (hc : c ∈ colors) :
    form (x*y*tracePair i j v) (slice i c x * slice j c y * v) =
    ((amp x : ℂ)^2 * (amp y : ℂ)^2 / 9) *
      form (tile i c * tile j c * tracePair i j v) v := by
  have he := mem_colors.mp hc
  conv_lhs =>
    enter [1,1]
    rw [← show hit i x = x from hx,← show hit j y = y from hy,hit_tiles,hit_tiles]
  simp only [sum_mul,mul_sum,form_sum_left]
  rw [sum_eq_single_of_mem c hc]
  · rw [sum_eq_single_of_mem c hc]
    · rw [overlap hm hn hs hi hj hd ht he he,form_self,form_self,
        ← Complex.ofReal_pow,← Complex.ofReal_pow,amp_slice hx'.1 hx he,amp_slice hy'.1 hy he]
      push_cast
      ring
    intro b hb h
    rw [overlap hm hn hs hi hj hd ht (mem_colors.mp hb) he,
      form_slice_zero hx'.2 (mem_colors.mp hb) he h,zero_mul,zero_mul]
  intro a ha h
  refine sum_eq_zero fun b hb => ?_
  rw [overlap hm hn hs hi hj hd ht (mem_colors.mp hb) (mem_colors.mp ha),
      form_slice_zero hy'.2 (mem_colors.mp ha) he h,mul_zero,zero_mul]

end Bilayer.Triplet.Cluster.Interior
