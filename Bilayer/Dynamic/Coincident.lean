module

public import Bilayer.Dynamic.Contract

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Coincident and partially overlapping edges -/

variable {i j k l : Site P} {u : Wave P} {z : ℂ}

theorem oneD_eq (hz : ‖z‖ = 1) (hu : aligned z u) (i j : Site P) :
    oneD u i j = 12 * C u i j := by
  rw [oneD,avg,C,avg,mul_apply_eq_comp]
  linarith only [three_axes hz hu hu i j]

@[simp] theorem oneD_self (u : Wave P) (i : Site P) : oneD u i i = 3 * mass u := by
  simp [oneD,avg,add_right,prodR_self]; ring

theorem oneD_comm (u : Wave P) (i j : Site P) : oneD u i j = oneD u j i := by
  rw [oneD,scalar_comm]; rfl

theorem scalar_dif (h : i ≠ j) (u : Wave P) : scalar i j u = u - dif i j u - dif i j u := by
  rw [scalar_swap h,LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,dif_apply]
  abel

theorem twoD_share (h : i ≠ j) (g : i ≠ l) (t : j ≠ l) (u : Wave P) :
    twoD u i j i l = oneD u j l := by
  have r := congrArg (prodR u) (dif_triangle h g t u)
  simp only [sub_right,add_right] at r
  rw [← dif_adj i j u (dif i l u),← dif_adj i l u (dif i j u),prodR_comm (dif i l u) (dif i j u)] at r
  simp only [twoD,oneD,avg,scalar_dif h,scalar_dif g,scalar_dif t,sub_right,sub_left,dif_adj i j u u]
  linarith only [r]

theorem twoD_self (h : i ≠ j) (u : Wave P) :
    twoD u i j i j = 3*mass u - 2*oneD u i j := by
  have r := dif_pair i j u u
  simp only [twoD,oneD,avg,scalar_dif h,sub_right,sub_left,prodR_self u,dif_adj i j u u]
  linarith only [r]

theorem negL_prod (v w : Wave P) :
    prodR (-v) w = -prodR v w := by simp [prodR,pairing]

theorem flow_pair (hz : ‖z‖ = 1) (hu : aligned z u) (h : i ≠ j) (g : k ≠ l) :
    3 * prodR (current i j u) (current k l u) =
      if i = k ∧ j = l then 6 * mass u - 2 * oneD u i j
      else if i = l ∧ j = k then -(6 * mass u - 2 * oneD u i j)
      else twoD u i k j l - twoD u i l j k := by
  split
  next e => rcases e with ⟨rfl,rfl⟩; exact flow_self hz hu _ _
  next e =>
    split
    next a =>
      rcases a with ⟨rfl,rfl⟩
      rw [current_swap j i,LinearMap.neg_apply,prodR_comm,negL_prod,mul_neg,flow_self hz hu]
    next a =>
      by_cases t : j ≠ k ∧ j ≠ l
      · exact flow_off hz hu h g t.1 t.2
      have s : i ≠ k ∧ i ≠ l := by grind
      rw [current_swap i j,LinearMap.neg_apply,negL_prod,mul_neg,flow_off hz hu h.symm g s.1 s.2,
        neg_sub,twoD_symm u j l,twoD_symm u j k]

end Bilayer.Dynamic
