module

public import Bilayer.Dynamic.Overlap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Reducing ordered products of three spin scalar products -/

variable {a b c d e f : Site P} {u : Wave P}

theorem scalar_move (a b c d : Site P) :
    perm a b * scalar c d = scalar (Equiv.swap a b c) (Equiv.swap a b d) * perm a b := by
  simp only [scalar,mul_sub,mul_add,sub_mul,add_mul,← mul_assoc]
  rw [perm_X,perm_T,perm_R]
  simp only [mul_assoc,perm_X,perm_T,perm_R]

theorem commute_apart (h : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (hda : d ≠ a) (hdb : d ≠ b) : Commute (scalar a b) (scalar c d) := by
  rw [Commute,SemiconjBy,scalar_swap h,sub_mul,add_mul,mul_sub,mul_add,one_mul,mul_one,
    scalar_move,Equiv.swap_apply_of_ne_of_ne hca hcb,Equiv.swap_apply_of_ne_of_ne hda hdb]

theorem scalar_triangle (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (v : Wave P) :
    scalar a b (scalar a c v) + scalar a c (scalar a b v) = scalar b c v + scalar b c v := by
  simp only [scalar_dif h,scalar_dif i,scalar_dif j,map_sub]
  have e := dif_triangle h i j v
  rw [show dif a b (dif a c v) = _ from eq_sub_of_add_eq e]
  abel

theorem comm_turn (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) :
    comm (scalar a b) (scalar a c) = comm (scalar b c) (scalar a b) := by
  have e : perm a b * scalar a c = scalar b c * perm a b := by
    rw [scalar_move,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne i.symm j.symm]
  have e' : perm a b * scalar b c = scalar a c * perm a b := by
    rw [scalar_move,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne i.symm j.symm]
  simp only [comm,scalar_swap h,sub_mul,add_mul,mul_add,mul_sub,one_mul,mul_one,e,e']
  abel

theorem scalar_square (h : a ≠ b) (v : Wave P) :
    scalar a b (scalar a b v) = v + v + v - (scalar a b v + scalar a b v) := by
  have h₂ : perm a b (perm a b v) = v := by rw [← mul_apply_eq_comp,perm_sq,one_apply_eq_self]
  simp only [scalar_swap h,LinearMap.sub_apply,LinearMap.add_apply,one_apply_eq_self,
    map_sub,map_add,h₂]
  abel

end Bilayer.Dynamic.Fourth
