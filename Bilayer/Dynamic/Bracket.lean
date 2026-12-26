module

public import Bilayer.Dynamic.Coincident

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The second commutator of a spin

On a distinct path a-b-c, the two terms with three longitudinal
components cancel. This identity uses the unscaled Pauli matrices. -/

def comm (A B : Op P) := A * B - B * A

theorem comm_sub (A B C : Op P) : comm A (B-C) = comm A B - comm A C := by
  simp only [comm,mul_sub,sub_mul]; abel

theorem comm_right {A B : Op P} (h : Commute A B) (C : Op P) :
    comm A (B*C) = B * comm A C := by
  rw [comm,comm,h.left_comm,mul_sub,mul_assoc]

theorem comm_left {A B : Op P} (h : Commute A B) (C : Op P) :
    comm A (C*B) = comm A C * B := by
  rw [comm,comm,sub_mul,h.symm.right_comm,← mul_assoc]

theorem perm_T (i j k : Site P) :
    perm i j * T k = T (Equiv.swap i j k) * perm i j := by
  apply LinearMap.ext
  intro w
  funext σ
  simp only [mul_apply_eq_comp,perm_apply,T_apply]
  congr 1
  funext a
  simp [toggle]

theorem perm_R (i j k : Site P) :
    perm i j * R k = R (Equiv.swap i j k) * perm i j := by
  rw [R,R,← mul_assoc,perm_X,mul_assoc,perm_T,mul_assoc]

variable {i j k l : Site P}

theorem quiet_T (h : i ≠ j) (g : i ≠ k) : Commute (perm j k) (T i) := by
  rw [Commute,SemiconjBy,perm_T,Equiv.swap_apply_of_ne_of_ne h g]

theorem quiet_R (h : i ≠ j) (g : i ≠ k) : Commute (perm j k) (R i) := by
  rw [Commute,SemiconjBy,perm_R,Equiv.swap_apply_of_ne_of_ne h g]

theorem quiet_X (h : i ≠ j) (g : i ≠ k) : Commute (perm j k) (X i) := by
  rw [Commute,SemiconjBy,perm_X,Equiv.swap_apply_of_ne_of_ne h g]

theorem quiet_scalar (h : i ≠ j) (g : i ≠ k) : Commute (X i) (scalar j k) := by
  rw [scalar]
  exact (((X_X i j).mul_right (X_X i k)).add_right ((X_T h).mul_right (X_T g))).sub_right
    ((X_R h).mul_right (X_R g))

theorem comm_path (h : i ≠ j) (g : i ≠ k) (f : j ≠ k) :
    comm (perm j k) (current i j) =
      X k * scalar i j - X j * scalar i k := by
  have h₁ : comm (perm j k) (R j) = flow R j k := by
    rw [comm,perm_R,Equiv.swap_apply_left,flow,sub_mul]
  have h₂ : comm (perm j k) (T j) = flow T j k := by
    rw [comm,perm_T,Equiv.swap_apply_left,flow,sub_mul]
  rw [cross_X h,comm_sub,comm_right (quiet_T h g),comm_right (quiet_R h g),
    h₁,h₂,cross_R f,cross_T f]
  simp only [scalar,mul_sub,mul_add,(X_T g.symm).left_comm,(X_R g.symm).left_comm,
    (X_X k i).left_comm,(X_X j i).left_comm,(X_X k j).eq,(X_T f.symm).eq,
    (X_R f.symm).eq,(X_T h.symm).left_comm,(X_R h.symm).left_comm]
  abel

theorem comm_own (i j : Site P) :
    comm (perm i j) (current i j) =
      X i - X j + (X i-X j) := by
  rw [comm,current_comm,mul_sub,sub_mul,← mul_assoc,perm_sq,one_mul,
    mul_assoc (X i),perm_sq,mul_one,← mul_assoc (perm i j) (X i),
    perm_X,Equiv.swap_apply_left,mul_assoc,perm_sq,mul_one]
  abel

end Bilayer.Dynamic
