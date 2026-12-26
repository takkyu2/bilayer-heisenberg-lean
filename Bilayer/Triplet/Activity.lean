module

public import Bilayer.Triplet.Derivation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-!
# Logarithmic derivatives without a choice of logarithm

For the exact vacuum-normalized vector x, activity i x is the part of the
connected creation operator meeting i. Derivatives at different sites
count exactly the same coefficient wherever their supports overlap.
-/

def activity (i : R) (x : Poly R) := hit i x * reciprocal x
def weighted (x : Poly R) := number x * reciprocal x

theorem weighted_eq (x : Poly R) : weighted x = ∑ i, activity i x := by
  simp only [weighted, number_eq, sum_mul, activity]

theorem activity_mul {x : Poly R} (hx : x 0 = 1) (i : R) :
    activity i x * x = hit i x := by rw [activity, mul_assoc, reciprocal_mul hx, mul_one]

theorem weighted_mul {x : Poly R} (hx : x 0 = 1) :
    weighted x * x = number x := by rw [weighted, mul_assoc, reciprocal_mul hx, mul_one]

theorem cancel_right {x y z : Poly R} (hx : x 0 = 1) (h : y*x = z*x) : y = z := by
  have ht := congrArg (· * reciprocal x) h
  simpa only [mul_assoc, mul_reciprocal hx, mul_one] using ht

@[simp] theorem hit_activity (i : R) (x : Poly R) : hit i (activity i x) = activity i x := by
  rw [activity, hit_mul, hit_twice, hit_annihilate, add_zero]

theorem activity_sq (i : R) (x : Poly R) : activity i x * activity i x = 0 := by
  simpa only [hit_activity] using hit_annihilate i (activity i x) (activity i x)

theorem activity_zero {i : R} {k : Key R} (hk : i ∉ occ k) (x : Poly R) :
    activity i x k = 0 := by rw [← hit_activity i x, hit_apply, ite_eq_right hk]

@[simp] theorem activity_vac (i : R) (x : Poly R) : activity i x 0 = 0 :=
  activity_zero (by simp) _

theorem hit_cross (i j : R) {x : Poly R} (hx : x 0 = 1) :
    hit i (activity j x) = hit j (activity i x) := by
  apply cancel_right hx
  have h : hit i (activity j x * x) = hit j (activity i x * x) := by
    rw [activity_mul hx, activity_mul hx, hit_comm]
  rw [hit_mul, hit_mul] at h
  have h' : activity j x * hit i x = activity i x * hit j x := by
    rw [← activity_mul hx, ← activity_mul hx, mul_left_comm]
  rw [h'] at h
  exact add_right_cancel h

theorem activity_eq (i j : R) {x : Poly R} (hx : x 0 = 1) {k : Key R}
    (hi : i ∈ occ k) (hj : j ∈ occ k) : activity i x k = activity j x k := by
  rw [← ite_eq_left (t := activity i x k) (e := 0) hj, ← hit_apply, hit_cross j i hx,
    hit_apply, ite_eq_left hi]

@[simp] theorem weighted_vac (x : Poly R) : weighted x 0 = 0 := by simp [weighted_eq]

theorem weighted_coeff {x : Poly R} (hx : x 0 = 1) {k : Key R} {i : R} (hi : i ∈ occ k) :
    weighted x k = (size k : ℂ) * activity i x k := by
  rw [weighted_eq, Triplet.sum_apply, ← sum_subset (subset_univ (occ k))
    (fun j _ hj => activity_zero hj x)]
  rw [sum_congr rfl (fun j hj => activity_eq j i hx hj hi), sum_const, nsmul_eq_mul]
  rfl

theorem total_weighted {x : Poly R} (hx : x 0 = 1) :
    total (weighted x) = ∑ i, total (activity i x) := by
  rw [total]
  conv_rhs => simp only [total]; rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rcases (occ k).eq_empty_or_nonempty with hk | ⟨i,hi⟩
  · simp [(occ_empty k).mp hk]
  rw [weighted_coeff hx hi, norm_mul, Complex.norm_natCast]
  rw [← sum_subset (subset_univ (occ k)) (fun j _ hj => by rw [activity_zero hj, norm_zero])]
  rw [sum_congr rfl (fun j hj => congrArg norm (activity_eq j i hx hj hi)), sum_const, nsmul_eq_mul]
  rfl

/-- Exactly remove the i-site from the wavefunction. -/
theorem strip (i : R) {x : Poly R} (hx : x 0 = 1) :
    away i x = (1 - activity i x) * x := by
  rw [away_eq,sub_mul,one_mul,activity_mul hx]

theorem restore (i : R) {x : Poly R} (hx : x 0 = 1) :
    (1 + activity i x) * away i x = x := by
  rw [strip i hx, ← mul_assoc, add_mul, one_mul, mul_sub, mul_one, activity_sq]
  ring

def localFactor (i j : R) (x : Poly R) :=
  (1 + activity i x) * (1 + away i (activity j x))

def localInverse (i j : R) (x : Poly R) :=
  (1 - activity i x) * (1 - away i (activity j x))

def outside (i j : R) (x : Poly R) := away i (away j x)

theorem remove_pair (i j : R) {x : Poly R} (hx : x 0 = 1) :
    outside i j x = localInverse i j x * x := by
  rw [outside,strip j hx,away_mul,map_sub,away_one,strip i hx,localInverse]
  ring

@[simp] theorem local_cancel (i j : R) (x : Poly R) :
    localFactor i j x * localInverse i j x = 1 := by
  have h (a : Poly R) (ha : a*a = 0) : (1+a)*(1-a) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, ha]
    ring
  rw [localFactor,localInverse,mul_mul_mul_comm,h _ (activity_sq _ _),
      h _ (by rw [← away_mul,activity_sq,map_zero]),one_mul]

theorem restore_pair (i j : R) {x : Poly R} (hx : x 0 = 1) :
    localFactor i j x * outside i j x = x := by
  rw [remove_pair i j hx, ← mul_assoc, local_cancel, one_mul]

theorem total_local {i j : R} {x : Poly R} {r : ℝ}
    (hi : total (activity i x) ≤ r) (hj : total (activity j x) ≤ r) :
    total (localFactor i j x) ≤ (1+r)^2 ∧ total (localInverse i j x) ≤ (1+r)^2 := by
  have hr := (total_nonneg _).trans hi
  have hj' := (total_away i _).trans hj
  rw [sq,localFactor,localInverse]
  constructor
  · refine (total_mul _ _).trans (mul_le_mul ((total_add _ _).trans ?_)
      ((total_add _ _).trans ?_) (total_nonneg _) (by positivity))
    · simpa using hi
    · simpa using hj'
  · refine (total_mul _ _).trans (mul_le_mul ((total_sub _ _).trans ?_)
      ((total_sub _ _).trans ?_) (total_nonneg _) (by positivity))
    · simpa using hi
    · simpa using hj'

end Bilayer.Triplet
