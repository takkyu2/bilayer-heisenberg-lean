module

public import Bilayer.Dynamic.TestEdge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # The current tested against a spin and a scalar bond -/

variable {i j k l r : Site P} {u : Wave P} {z : ℂ}

theorem spin_comm (h : i ≠ j) :
    comm (X i) (current i j) =
      (X i * X j - scalar i j) + (X i * X j - scalar i j) := by
  rw [cross_X h,comm,mul_sub,sub_mul,← mul_assoc,← mul_assoc,
    (X_R h).symm.right_comm,(X_T h).symm.right_comm,TX',RX,XT,XR,negL,negL,scalar]
  abel

theorem spin_quiet (h : i ≠ j) (a : r ≠ i) (b : r ≠ j) :
    comm (X r) (current i j) = 0 := by
  rw [cross_X h,comm_sub,comm,comm,((X_T a).mul_right (X_R b)).eq,
    ((X_R a).mul_right (X_T b)).eq,sub_self,sub_self,sub_self]

def signAt {A : Type} [DecidableEq A] (i j r : A) : ℝ :=
  if r=i then -2 else if r=j then 2 else 0

theorem scalar_test (hz : ‖z‖ = 1) (hu : aligned z u) {v : Wave P}
    (hv : aligned z v) (h : i ≠ j) (r : Site P) :
    3 * prodR u (comm (X r) (current i j) v) =
      2*signAt i j r * prodR u (scalar i j v) := by
  unfold signAt
  split
  next e =>
    subst r
    simp only [spin_comm h,LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,
      add_right,sub_right]
    linarith only [three_axes hz hu hv i j]
  next e =>
    split
    next e =>
      subst r
      rw [current_swap,comm_negative,LinearMap.neg_apply,negR_prod,scalar_comm i j]
      simp only [spin_comm h.symm,LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,
        add_right,sub_right]
      linarith only [three_axes hz hu hv j i]
    next t => simp [spin_quiet h e t,prodR,pairing]

theorem current_test (hz : ‖z‖ = 1) (hu : aligned z u)
    (h : i ≠ j) (r : Site P) :
    3 * prodR (current i j u) (X r u) = signAt i j r * oneD u i j := by
  have he := scalar_test hz hu hu h r
  rw [comm,LinearMap.sub_apply,sub_right,mul_apply_eq_comp,mul_apply_eq_comp,← X_adj,
    sub_eq_add_neg,← current_adj,prodR_comm (X r u)] at he
  unfold oneD avg
  linarith only [he]

theorem current_scalar_comm (h : k ≠ l) (i j : Site P) :
    comm (scalar k l) (current i j) =
      comm (perm k l) (current i j) + comm (perm k l) (current i j) := by
  simp only [scalar_swap h,comm,sub_mul,mul_sub,add_mul,mul_add,mul_one,one_mul]
  abel

theorem comm_prod (A B C : Op P) :
    comm (A*B) C = comm A C * B + A * comm B C := by
  simp only [comm,mul_sub,sub_mul,mul_assoc]
  abel

def mixed {A : Type} [DecidableEq A] (D : A → A → ℝ) (F : A → A → A → A → ℝ)
    (i j r k l : A) :=
  signAt i j r * F i j k l + checkEdge D F r i j k l

theorem current_mixed (hz : ‖z‖ = 1) (hu : aligned z u)
    (h : i ≠ j) (g : k ≠ l) (a : r ≠ k) (b : r ≠ l) :
    3 * prodR (current i j u) (X r (scalar k l u)) =
      mixed (oneD u) (twoD u) i j r k l := by
  have he := congrArg (avg u) (comm_prod (X r) (scalar k l) (current i j))
  rw [comm] at he
  simp only [avg,current_scalar_comm g,
    LinearMap.add_apply,LinearMap.sub_apply,mul_apply_eq_comp,map_add,add_right,sub_right] at he
  have hx : prodR u (X r (scalar k l (current i j u))) =
      prodR (current i j u) (X r (scalar k l u)) := by
    rw [← X_adj,← scalar_adj,prodR_comm,← mul_apply_eq_comp,← (quiet_scalar a b).eq]
    rfl
  rw [hx,sub_eq_add_neg,← current_adj i j u] at he
  rw [mixed,twoD,scalar_adj]
  linarith only [he,test_edge hz hu h g r,scalar_test hz hu (hu.scalar' k l) h r]

end Bilayer.Dynamic
