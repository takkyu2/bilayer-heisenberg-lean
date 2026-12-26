module

public import Bilayer.Dynamic.Scalar

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The vector current on an edge -/

variable {i j k l : Site P}

def flow (A : Site P → Op P) (i j : Site P) := (A j-A i)*perm i j
def current (i j : Site P) := flow X i j

theorem perm_comm (i j : Site P) : perm i j = perm j i := by
  apply LinearMap.ext
  intro w
  funext σ
  simp [perm_apply,Equiv.swap_comm i j]

theorem perm_sq (i j : Site P) : perm i j * perm i j = 1 := by
  apply LinearMap.ext
  intro w
  funext σ
  simp [mul_apply_eq_comp,perm_apply,Function.comp_def]

theorem perm_X (i j k : Site P) :
    perm i j * X k = X (Equiv.swap i j k) * perm i j := by
  apply LinearMap.ext
  intro w
  funext σ
  simp [mul_apply_eq_comp,perm_apply,X_apply]

theorem negL (A B : Op P) : (-A)*B = -(A*B) := by
  apply LinearMap.ext; intro v; simp [mul_apply_eq_comp]

theorem negR (A B : Op P) : A*(-B) = -(A*B) := by
  apply LinearMap.ext; intro v; simp [mul_apply_eq_comp]

theorem current_swap (i j : Site P) : current i j = -current j i := by
  rw [current,current,flow,flow,perm_comm i j,show X j-X i = -(X i-X j) by abel,negL]

theorem current_comm (i j : Site P) :
    current i j = perm i j * X i - X i * perm i j := by
  rw [current,flow,sub_mul,perm_X,Equiv.swap_apply_left]

theorem double_perm (h : i ≠ j) :
    perm i j + perm i j = 1 + X i * X j + T i * T j - R i * R j := by
  apply LinearMap.ext
  intro u
  funext σ
  simp only [LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,perm_apply,
    Pi.add_apply,Pi.sub_apply]
  rw [← two_mul]
  exact swap_local h u σ

theorem twice_eq {A B : Op P} (h : A + A = B + B) : A = B := by
  apply LinearMap.ext; intro v; funext σ
  have e := congrArg (fun O : Op P => O v σ) h
  change A v σ + A v σ = B v σ + B v σ at e
  rw [← two_mul,← two_mul] at e
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e

theorem XT (i : Site P) : X i * T i = R i := rfl
theorem TX' (i : Site P) : T i * X i = - R i := TX i

theorem cross_X (h : i ≠ j) :
    current i j = T i * R j - R i * T j := by
  rw [current,flow]
  apply twice_eq
  rw [← mul_add,double_perm h,sub_mul,mul_sub,mul_add,mul_add,mul_one,
    mul_sub,mul_add,mul_add,mul_one,(X_X j i).left_comm,(X_T h.symm).left_comm,
    (X_R h.symm).left_comm]
  simp only [← mul_assoc (X i),XX,XT,XR,one_mul,mul_one]
  abel

theorem cross_T (h : i ≠ j) :
    flow T i j = R i * X j - X i * R j := by
  rw [flow]
  apply twice_eq
  rw [← mul_add,double_perm h,sub_mul,mul_sub,mul_add,mul_add,mul_one,
    mul_sub,mul_add,mul_add,mul_one,(X_T h).symm.left_comm,(T_T j i).left_comm,
    (R_T h).symm.left_comm]
  simp only [← mul_assoc (T i),TT,TR,TX',one_mul,mul_one,negL,negR]
  abel

theorem cross_R (h : i ≠ j) :
    flow R i j = T i * X j - X i * T j := by
  rw [flow]
  apply twice_eq
  rw [← mul_add,double_perm h,sub_mul,mul_sub,mul_add,mul_add,mul_one,
    mul_sub,mul_add,mul_add,mul_one,(X_R h).symm.left_comm,(R_T h.symm).left_comm,
    (R_R j i).left_comm]
  simp only [← mul_assoc (R i),RR,RT,RX,one_mul,mul_one,negR,negL]
  abel

end Bilayer.Dynamic
