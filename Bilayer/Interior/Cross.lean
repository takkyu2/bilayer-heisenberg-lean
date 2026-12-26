module

public import Bilayer.Interior.Form

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Function Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M N S : Finset R}
variable {z u : ℝ}

theorem cross
    (h : i ≠ j) (hm : Lies M x) (hn : Lies N y) (hs : Lies S v)
    (hi : i ∈ S) (hj : j ∈ S) (hx : Filled i x) (hy : Filled j y)
    (h₀ : Clear j x) (h₁ : Clear i y)
    (hd : Disjoint M N) (ht : Disjoint (M.erase i ∪ N.erase j) S)
    (hx' : Isotropic x) (hy' : Isotropic y) :
    form (x*y*tracePair i j v) (tracePair i j (x*y)*v) =
    ((amp x : ℂ)^2 * (amp y : ℂ)^2 / 9) * (amp (tracePair i j v) : ℂ)^2 := by
  rw [trace_prod h h₀ h₁,sum_mul,form_sum_right,← form_self (tracePair i j v),← form_trace,metric,sum_mul,
    form_sum_left,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [smul_mul_assoc,form_smul_right,channel hm hn hs hi hj hx hy hd ht hx' hy' ha,
    smul_mul_assoc,form_smul_left]
  simp only [map_intCast]
  ring

def mix (i j : R) (x y v : Poly R) :=
  x*y*tracePair i j v - tracePair i j (x*y)*v

theorem amp_sub_sq (x y : Poly R) :
    amp (x-y)^2 = amp x^2 + amp y^2 - 2 * (form x y).re := by
  have e : (form y x).re = (form x y).re := by rw [form_comm,Complex.conj_re]
  rw [amp_sq_eq,form_sub_left,form_sub_right,form_sub_right,Complex.sub_re,
    Complex.sub_re,Complex.sub_re,e,← amp_sq_eq,← amp_sq_eq]
  ring

theorem supports (hm : Lies M x) (hn : Lies N y) (h₀ : j ∉ M) (h₁ : i ∉ N) :
    Lies (M.erase i ∪ N.erase j) (tracePair i j (x*y)) := by
  have he : ((M ∪ N).erase i).erase j = M.erase i ∪ N.erase j := by
    ext k
    by_cases h : k = i
    · simp [h,h₁]
    by_cases h' : k = j <;> simp [h,h',h₀]
  rw [← he]
  exact lies_trace (hm.mul hn) i j

omit [Fintype R] in
theorem clean (ht : Disjoint (M.erase i ∪ N.erase j) S) :
    Disjoint (M ∪ N) ((S.erase i).erase j) := by
  refine disjoint_left.mpr ?_
  intro k hk hs
  obtain ⟨hj,hi,hk'⟩ := (show k ≠ j ∧ k ≠ i ∧ k ∈ S by simpa using hs)
  apply disjoint_left.mp ht _ hk'
  simpa [hi,hj] using hk

theorem identity
    (h : i ≠ j) (hm : Lies M x) (hn : Lies N y) (hs : Lies S v)
    (hi : i ∈ S) (hj : j ∈ S) (hx : Filled i x) (hy : Filled j y)
    (h₀ : Clear j x) (h₁ : Clear i y)
    (hd : Disjoint M N) (ht : Disjoint (M.erase i ∪ N.erase j) S)
    (hx' : Isotropic x) (hy' : Isotropic y) (hm' : j ∉ M) (hn' : i ∉ N) :
    amp (mix i j x y v)^2 =
      (amp x * amp y)^2 * (7/9 * amp (tracePair i j v)^2 + amp v^2 / 3) := by
  rw [mix,amp_sub_sq,cross h hm hn hs hi hj hx hy h₀ h₁ hd ht hx' hy',
    amp_mul (hm.mul hn) (lies_trace hs i j) (clean ht),amp_mul hm hn hd,
    amp_mul (supports hm hn hm' hn') hs ht, mul_pow (amp (tracePair i j (x*y))),
    amp_trace_prod_sq h hm hn hd hx h₀ h₁ hy hx'.2 hx'.1]
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.ofReal_re]
  ring

end Bilayer.Triplet.Cluster.Interior
