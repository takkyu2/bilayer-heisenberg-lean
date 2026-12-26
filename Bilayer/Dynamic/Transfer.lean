module

public import Bilayer.Dynamic.Address

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The real-space identities for radial polynomials -/

def central (u : Wave (box n g)) (k : ℕ) (x : Addr) :=
  ∑ j : Mode n, data u (place j x) j k

def offset (u : Wave (box n g)) (k : ℕ) (p : Mode n) (x : Addr) :=
  (∑ j : Mode n, ∑ i : Mode n, data u i j k * kernel p i (place j x)) / vol (box n g)

theorem offset_sum (u : Wave (box n g)) (k : ℕ) (x : Addr) :
    ∑ p, offset u k p x = central u k x := by
  unfold offset central
  rw [← sum_div,sum3]
  simp only [← mul_sum,kernel,basis_orth,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  apply (div_eq_iff (vol_pos _).ne').mpr
  rw [sum_mul]; rfl

theorem offset_vertical (u : Wave (box n g)) (k : ℕ) (p : Mode n) :
    offset u k p vertical = -parityM p * densityAt u p k := by
  rw [offset,fourier,sum_comm]
  simp only [place_vertical,kernel_rung,← mul_div_assoc,mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm ..

theorem offset_home (u : Wave (box n g)) (k : ℕ) (p : Mode n) :
    offset u k p home = densityAt u p k := by
  rw [offset,fourier,sum_comm]; simp

theorem offset_rec (u : Wave (box n g)) (k : ℕ) (p : Mode n) (x : Addr) :
    -(offset u k p (join x east) + offset u k p (join x north) +
      offset u k p (join x west) + offset u k p (join x south)) =
    (4*zeta p) * offset u k p x := by
  simp only [offset,place_join,← add_div,← neg_div,← mul_div_assoc,mul_sum,
    ← sum_add_distrib,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [← mul_add,← mul_neg,kernel_plane]
  ring

theorem radial_central (u : Wave (box n g)) (k m : ℕ) (x : Addr) :
    radial (central u k) m x = ∑ p, (4*zeta p)^m * offset u k p x := by
  induction m generalizing x with
  | zero => simp [radial,offset_sum]
  | succ m ih =>
    simp only [radial,ih,← sum_add_distrib,← sum_neg_distrib,← mul_add,← mul_neg,
      offset_rec,pow_succ,mul_assoc]

def symbol (m : ℕ) (b : Bool) (p : Mode n) :=
  (4*zeta p)^m * (if b then parityM p else 1)

theorem transfer (u : Wave (box n g)) (k m : ℕ) (b : Bool) :
    ∑ p, symbol m b p * spectrum u p k = filtered (central u k) m b := by
  rw [peel_flip _ _ (by intro p; simp [symbol])]
  cases b <;> simp [filtered,radial_central,offset_vertical,offset_home,symbol,mul_assoc]

end Bilayer.Dynamic
