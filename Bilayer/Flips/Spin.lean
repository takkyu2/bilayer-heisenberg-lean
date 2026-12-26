module

public import Bilayer.Dynamic.Contract

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Flips
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}
variable {i j k l : Site P} {u : Wave P} {z : ℂ}

/-! Four distinct sites. A rotation of all spins relates four diagonal
entries to the three choices of two transverse entries. -/

def axisSum (P : Period) : Op P := ∑ i, R i

theorem axis_apply (v : Wave P) : axisSum P v = ∑ i, R i v := by
  simp [axisSum,LinearMap.sum_apply]

theorem axis_zero (h : Singlet u) : axisSum P u = 0 := by
  have a : axisSum P u = jump true u - jump false u := by
    rw [axis_apply]
    funext σ
    simp only [Finset.sum_apply,Pi.sub_apply,jump,← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    cases h : σ i <;> simp [move,h,spin]
  rw [a,h.2,h.2,sub_self]

def drift (A : Op P) := axisSum P * A - A * axisSum P

theorem product (A B : Op P) : drift (A * B) = drift A * B + A * drift B := by
  simp only [drift,sub_mul,mul_sub,mul_assoc]
  abel

theorem no_cost (h : Singlet u) (A : Op P) : avg u (drift A) = 0 := by
  have hj : prodR (axisSum P u) (A u) = -prodR u (axisSum P (A u)) := by
    simp only [axis_apply,sum_prodR,prodR_sum,R_adj,sum_neg_distrib]
  rw [axis_zero h] at hj
  simp only [avg,drift,LinearMap.sub_apply,mul_apply_eq_comp,axis_zero h,map_zero,sub_zero]
  simpa [prodR,pairing] using hj.symm

theorem drift_X (i : Site P) : drift (X i) = -(T i + T i) := by
  rw [drift,axisSum,sum_mul,mul_sum,← sum_sub_distrib,sum_eq_single i]
  · rw [RX,XR]; abel
  · exact fun j _ h => sub_eq_zero.mpr (X_R h.symm).symm.eq
  simp

theorem drift_T (i : Site P) : drift (T i) = X i + X i := by
  rw [drift,axisSum,sum_mul,mul_sum,← sum_sub_distrib,sum_eq_single i]
  · rw [RT,TR]; abel
  · exact fun j _ h => sub_eq_zero.mpr (R_T h).eq
  simp

end Bilayer.Dynamic.Flips
