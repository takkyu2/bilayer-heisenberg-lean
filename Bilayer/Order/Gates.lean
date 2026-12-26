module

public import Bilayer.Order.Spin
public import Bilayer.Walls

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Order
open Translation Response

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A commuting real circuit on the bipartite bonds -/

open RP (Link)

def src (e : Link P) : Site P := (e.1,false)
def dst (e : Link P) : Site P := (e.1 - q P (step P e.2),true)
theorem across (e f : Link P) : src e ≠ dst f := by simp [src,dst]

theorem op_neg_mul (A B : Op P) : (-A)*B = -(A*B) := neg_mul A B
theorem op_mul_neg (A B : Op P) : A*(-B) = -(A*B) := mul_neg A B

def Anti (A B : Op P) := A * B = -(B * A)

section
variable {A B C : Op P}

theorem Anti.symm (h : Anti A B) : Anti B A := by
  unfold Anti at *
  rw [h,neg_neg]

theorem Anti.left (h : Anti A B) (h' : Commute C B) : Anti (A * C) B := by
  unfold Anti at *
  rw [mul_assoc, h'.eq, ← mul_assoc,h,op_neg_mul,mul_assoc]

theorem Anti.right (h : Anti A B) (h' : Commute C B) : Anti (C * A) B := by
  unfold Anti at *
  rw [mul_assoc,h,op_mul_neg, ← mul_assoc,h'.eq,mul_assoc]

theorem Anti.both (h : Anti A B) (h' : Anti C B) : Commute (A * C) B := by
  unfold Anti at *
  show A * C * B = _
  rw [mul_assoc,h',op_mul_neg,← mul_assoc,h,op_neg_mul,mul_assoc,neg_neg]
end

theorem XT_anti (i : Site P) : Anti (X i) (T i) := (show Anti (T i) (X i) from TX i).symm
theorem XR_anti (i : Site P) : Anti (X i) (R i) := by rw [Anti,XR,RX,neg_neg]
theorem RT_anti (i : Site P) : Anti (R i) (T i) := by rw [Anti,RT,TR,neg_neg]

def K (e : Link P) := R (src e) * T (dst e)

theorem KK (e : Link P) : K e * K e = -1 := by
  unfold K
  rw [mul_assoc,← mul_assoc (T _),(R_T (across e e)).symm.eq,mul_assoc (R _),
    TT,mul_one,RR]

theorem K_K (e f : Link P) : Commute (K e) (K f) :=
  ((R_R _ _).mul_right (R_T (across e f))).mul_left
    (((R_T (across f e)).symm).mul_right (T_T _ _))

theorem K_adj (e : Link P) (v w : Wave P) : prodR (K e v) w = -prodR v (K e w) := by
  rw [K,mul_apply_eq_comp,R_adj,T_adj,← mul_apply_eq_comp,(R_T (across e e)).symm.eq]

theorem K_pair (e : Link P) (v w : Wave P) : prodR (K e v) (K e w) = prodR v w := by
  rw [K_adj,← mul_apply_eq_comp,KK,LinearMap.neg_apply,one_apply_eq_self]
  simp [prodR,pairing]

structure Angle where
  a : ℝ
  b : ℝ
  norm : a^2 + b^2 = 1

def Angle.c (x : Angle) := x.a^2 - x.b^2
def Angle.s (x : Angle) := 2*x.a*x.b

def gate (x : Angle) (e : Link P) : Op P :=
  (x.a : ℂ) • (1 : Op P) - (x.b : ℂ) • K e

theorem gate_comm (x : Angle) {A : Op P} {e : Link P} (h : Commute A (K e)) :
    Commute A (gate x e) :=
  ((Commute.one_right A).smul_right _).sub_right (h.smul_right _)

theorem gate_gate (x y : Angle) (e f : Link P) : Commute (gate x e) (gate y f) :=
  gate_comm y (gate_comm x (K_K f e)).symm

theorem gate_apply (x : Angle) (e : Link P) (v : Wave P) :
    gate x e v = (x.a : ℂ) • v - (x.b : ℂ) • K e v := rfl

theorem gate_pair (x : Angle) (e : Link P) (v w : Wave P) :
    prodR (gate x e v) (gate x e w) = prodR v w := by
  simp only [gate_apply,sub_left,sub_right,scale_left,prodR_scale]
  rw [K_pair,K_adj]
  linear_combination prodR v w * x.norm

theorem gate_mass (x : Angle) (e : Link P) (v : Wave P) :
    mass (gate x e v) = mass v := by
  rw [← prodR_self,gate_pair,prodR_self]

theorem gate_free (x : Angle) {e : Link P} {A : Op P} (h : Commute A (K e)) (v : Wave P) :
    avg (gate x e v) A = avg v A := by
  rw [avg,← mul_apply_eq_comp,(gate_comm x h).eq,mul_apply_eq_comp,gate_pair,avg]

theorem gate_cross (x : Angle) {e : Link P} {A : Op P} (h : Anti A (K e)) (v : Wave P) :
    avg (gate x e v) A = x.c * avg v A - x.s * avg v (A * K e) := by
  have ha : K e (A v) = -(A (K e v)) := by
    rw [← mul_apply_eq_comp,show K e * A = -(A * K e) from h.symm,LinearMap.neg_apply,mul_apply_eq_comp]
  have hk : prodR (K e v) (A (K e v)) = -prodR v (A v) := by
    rw [show A (K e v) = -K e (A v) by rw [ha,neg_neg],← K_pair e v (A v)]
    simp [prodR,pairing]
  have hk' : prodR (K e v) (A v) = prodR v (A (K e v)) := by
    rw [K_adj,ha]
    simp [prodR,pairing]
  simp only [avg,gate_apply,map_sub,map_smul,sub_left,sub_right,scale_left,prodR_scale,
    hk,hk',mul_apply_eq_comp,Angle.c,Angle.s]
  ring

end Bilayer.Order
