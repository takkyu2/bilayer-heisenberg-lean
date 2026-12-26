module

public import Bilayer.Order.Variational

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # Real unitary rotations with either endpoint distinguished -/

variable {i j k t : Site P} {A : Op P}

def edge (i j : Site P) := (spin i.2 : ℂ) • (R i * T j)
def rot (x : Angle) (i j : Site P) : Op P := (x.a : ℂ) • (1 : Op P) + (x.b : ℂ) • edge i j

theorem edge_square (h : i ≠ j) : edge i j * edge i j = -1 := by
  rw [edge,smul_mul_assoc,mul_smul_comm,smul_smul,← Complex.ofReal_mul,spin_sq,
    Complex.ofReal_one,one_smul,mul_assoc,← mul_assoc (T j),(R_T h).symm.eq,
    mul_assoc (R i),TT,mul_one,RR]

theorem edge_comm (h : i ≠ t) (h' : k ≠ j) : Commute (edge i j) (edge k t) :=
  ((((R_R _ _).mul_right (R_T h)).mul_left
    (((R_T h').symm).mul_right (T_T _ _))).smul_left _).smul_right _

theorem edge_adj (h : i ≠ j) (v w : Wave P) :
    prodR (edge i j v) w = -prodR v (edge i j w) := by
  simp only [edge,LinearMap.smul_apply,scale_left,prodR_scale,mul_apply_eq_comp]
  rw [R_adj,T_adj,← mul_apply_eq_comp,(R_T h).symm.eq,mul_apply_eq_comp,mul_neg]

theorem edge_pair (h : i ≠ j) (v w : Wave P) :
    prodR (edge i j v) (edge i j w) = prodR v w := by
  rw [edge_adj h,← mul_apply_eq_comp,edge_square h,LinearMap.neg_apply,one_apply_eq_self]
  simp [prodR,pairing]

theorem rot_comm (x : Angle) (h : Commute A (edge i j)) : Commute A (rot x i j) :=
  ((Commute.one_right A).smul_right _).add_right (h.smul_right _)

theorem rot_apply (x : Angle) (i j : Site P) (v : Wave P) :
    rot x i j v = (x.a : ℂ) • v + (x.b : ℂ) • edge i j v := rfl

theorem rot_pair (x : Angle) (h : i ≠ j) (v w : Wave P) :
    prodR (rot x i j v) (rot x i j w) = prodR v w := by
  simp only [rot_apply,Response.add_left,Response.add_right,scale_left,prodR_scale]
  rw [edge_pair h,edge_adj h]
  linear_combination prodR v w * x.norm

theorem rot_mass (x : Angle) (h : i ≠ j) (v : Wave P) :
    mass (rot x i j v) = mass v := by
  rw [← prodR_self,rot_pair x h,prodR_self]

theorem rot_free (x : Angle) (h : i ≠ j) (ha : Commute A (edge i j)) (v : Wave P) :
    avg (rot x i j v) A = avg v A := by
  rw [avg,← mul_apply_eq_comp,(rot_comm x ha).eq,mul_apply_eq_comp,rot_pair x h,avg]

theorem rot_cross (x : Angle) (h : i ≠ j) (ha : Anti A (edge i j)) (v : Wave P) :
    avg (rot x i j v) A = x.c * avg v A + x.s * avg v (A * edge i j) := by
  have hn : edge i j (A v) = -(A (edge i j v)) := by
    rw [← mul_apply_eq_comp,show edge i j * A = -(A * edge i j) from ha.symm,
      LinearMap.neg_apply,mul_apply_eq_comp]
  have hk : prodR (edge i j v) (A (edge i j v)) = -prodR v (A v) := by
    rw [show A (edge i j v) = -edge i j (A v) by rw [hn,neg_neg],← edge_pair h v (A v)]
    simp [prodR,pairing]
  have hk' : prodR (edge i j v) (A v) = prodR v (A (edge i j v)) := by
    rw [edge_adj h,hn]
    simp [prodR,pairing]
  simp only [avg,rot_apply,map_add,map_smul,Response.add_left,Response.add_right,
    scale_left,prodR_scale,hk,hk',mul_apply_eq_comp,Angle.c,Angle.s]
  ring

end Bilayer.Sweep
