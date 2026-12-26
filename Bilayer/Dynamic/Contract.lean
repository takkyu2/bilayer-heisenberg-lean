module

public import Bilayer.Dynamic.Current

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Reduction of two disjoint currents to a difference of contractions -/

variable {i j k l : Site P} {u : Wave P} {z : ℂ}

theorem flow_eq (hz : ‖z‖ = 1) (hu : aligned z u) (i j k l : Site P) :
    prodR (flow R i j u) (flow R k l u) = prodR (current i j u) (current k l u) ∧
    prodR (flow R i j u) (flow R k l u) = prodR (flow T i j u) (flow T k l u) := by
  have h := hu.perm' i j
  have h' := hu.perm' k l
  constructor
  · simp only [current,flow,mul_apply_eq_comp,LinearMap.sub_apply,
      sub_right,sub_left,skew_equal hz h h']
  simp only [flow,mul_apply_eq_comp,LinearMap.sub_apply,
    sub_right,sub_left,skew_equal_toggle h.1 h'.1]

theorem current_adj (i j : Site P) (v w : Wave P) :
    prodR (current i j v) w = -prodR v (current i j w) := by
  simp only [current_comm,LinearMap.sub_apply,mul_apply_eq_comp,sub_left,sub_right,
    perm_adj,X_adj,neg_sub]

theorem flow_T_adj (h : i ≠ j) (v w : Wave P) :
    prodR (flow T i j v) w = -prodR v (flow T i j w) := by
  rw [cross_T h]
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,sub_left,sub_right,X_adj,R_adj]
  simp only [← mul_apply_eq_comp,(X_R h.symm).eq,(X_R h).symm.eq]
  abel

theorem flow_R_adj (h : i ≠ j) (v w : Wave P) :
    prodR (flow R i j v) w = prodR v (flow R i j w) := by
  rw [cross_R h]
  simp only [LinearMap.sub_apply,mul_apply_eq_comp,sub_left,sub_right,X_adj,T_adj]
  simp only [← mul_apply_eq_comp,(X_T h.symm).eq,(X_T h).symm.eq]

set_option maxHeartbeats 2000000 in
theorem disjoint_expansion (h : i ≠ j) (g : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    -(current i j * current k l) - flow T i j * flow T k l +
      flow R i j * flow R k l = scalar i k * scalar j l - scalar i l * scalar j k := by
  rw [cross_X h,cross_X g,cross_T h,cross_T g,cross_R h,cross_R g]
  simp only [scalar,mul_add,add_mul,mul_sub,sub_mul,mul_assoc]
  simp only [
    (X_X k j).left_comm,
    (X_T (Ne.symm hjk)).left_comm,
    (X_R (Ne.symm hjk)).left_comm,
    (X_T hjk).symm.left_comm,
    (T_T k j).left_comm,
    (R_T hjk).symm.left_comm,
    (X_R hjk).symm.left_comm,
    (R_T (Ne.symm hjk)).left_comm,
    (R_R k j).left_comm,
    (X_X l j).left_comm,
    (X_T (Ne.symm hjl)).left_comm,
    (X_R (Ne.symm hjl)).left_comm,
    (X_T hjl).symm.left_comm,
    (T_T l j).left_comm,
    (R_T hjl).symm.left_comm,
    (X_R hjl).symm.left_comm,
    (R_T (Ne.symm hjl)).left_comm,
    (R_R l j).left_comm,
    (X_X l k).eq,
    (X_T (Ne.symm g)).eq,
    (X_R (Ne.symm g)).eq,
    (X_T g).symm.eq,
    (T_T l k).eq,
    (R_T g).symm.eq,
    (X_R g).symm.eq,
    (R_T (Ne.symm g)).eq,
    (R_R l k).eq]
  abel


def oneD (u : Wave P) (i j : Site P) := avg u (scalar i j)

def twoD (u : Wave P) (i j k l : Site P) := prodR (scalar i j u) (scalar k l u)

theorem twoD_mul (u : Wave P) (i j k l : Site P) :
    twoD u i j k l = avg u (scalar i j * scalar k l) := by
  rw [twoD,scalar_adj]; rfl

theorem twoD_symm (u : Wave P) (i j k l : Site P) :
    twoD u i j k l = twoD u k l i j := prodR_comm ..

theorem flow_off (hz : ‖z‖ = 1) (hu : aligned z u)
    (h : i ≠ j) (g : k ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    3 * prodR (current i j u) (current k l u) =
      twoD u i k j l - twoD u i l j k := by
  obtain ⟨hr,ht⟩ := flow_eq hz hu i j k l
  rw [twoD_mul,twoD_mul,avg,avg,← sub_right,← LinearMap.sub_apply,
    ← disjoint_expansion h g hjk hjl]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.neg_apply,sub_right,add_right,
    mul_apply_eq_comp]
  have hm (a : Wave P) : prodR u (-a) = -prodR u a := by simp [prodR,pairing]
  rw [hm,← current_adj,← flow_R_adj h]
  rw [flow_T_adj h] at ht
  linarith only [hr,ht]

theorem flow_self (hz : ‖z‖ = 1) (hu : aligned z u) (i j : Site P) :
    3 * prodR (current i j u) (current i j u) =
      6 * mass u - 2 * oneD u i j := by
  have he : current i j * current i j = X i*X j + X i*X j - 1 - 1 := by
    rw [current,flow,mul_assoc,← mul_assoc (perm i j),mul_sub,perm_X,perm_X,
      Equiv.swap_apply_left,Equiv.swap_apply_right,← sub_mul,mul_assoc,perm_sq,mul_one,
      sub_mul,mul_sub,mul_sub,XX,XX,(X_X j i).eq]
    abel
  rw [current_adj,← mul_apply_eq_comp,he]
  simp only [LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,sub_right,add_right,
    mul_apply_eq_comp,prodR_self,oneD,avg]
  linarith only [three_axes hz hu hu i j]

end Bilayer.Dynamic
