module

public import Bilayer.Fourth.Joined

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Fourth
open Translation Response Bilayer.Order

open Ward hiding wave kernel

variable {P : Period} {n : ℕ} {g : ℝ}

open scoped BigOperators
open Dynamic.Lin
variable {u : Wave (box n g)}
variable {a b c d e f x : Addr}


/-! # The two steps of the commutator as signed monomials -/

structure Arm where
  a : Addr
  b : Addr
  c : Addr
  coeff : ℤ
  height : ℕ

def Arm.weight (g : ℝ) (r : Arm) := (r.coeff : ℝ) * g^r.height
def Arm.spin (u : Wave (box n g)) (p : Pose n) (r : Arm) :=
  X (view p r.c) (scalar (view p r.a) (view p r.b) u)
def Arm.step (r : Arm) : Arm := {r with height := r.height+1}
def Arm.minus (r : Arm) : Arm := {r with coeff := -r.coeff}

def bundle (u : Wave (box n g)) (p : Pose n) (A : List Arm) : Wave (box n g) :=
  (A.map fun r => (r.weight g:ℂ) • r.spin u p).sum

theorem bundle_cons (p : Pose n) (r : Arm) (A : List Arm) :
    bundle u p (r::A) = (r.weight g:ℂ) • r.spin u p + bundle u p A := by simp [bundle]

theorem bundle_append (p : Pose n) (A B : List Arm) :
    bundle u p (A++B) = bundle u p A + bundle u p B := by simp [bundle]

theorem bundle_step (p : Pose n) (A : List Arm) :
    bundle u p (A.map Arm.step) = (g:ℂ) • bundle u p A := by
  induction A with
  | nil => simp [bundle]
  | cons r A ih =>
    rw [List.map_cons,bundle_cons,bundle_cons,ih,smul_add,smul_smul]
    have h : r.step.weight g = g * r.weight g := by simp [Arm.step,Arm.weight,pow_succ]; ring
    rw [h,Complex.ofReal_mul]; rfl

theorem bundle_minus (p : Pose n) (A : List Arm) :
    bundle u p (A.map Arm.minus) = -bundle u p A := by
  induction A with
  | nil => simp [bundle]
  | cons r A ih =>
    rw [List.map_cons,bundle_cons,bundle_cons,ih,neg_add]
    have h : r.minus.weight g = -r.weight g := by simp [Arm.minus,Arm.weight]
    rw [h,Complex.ofReal_neg,neg_smul]; rfl

def branch (i : Addr) (H : Addr → List Arm) :=
  (H (join i vertical)).map Arm.step ++ H (join i east) ++ H (join i north) ++
    H (join i west) ++ H (join i south)

theorem read_branch (p : Pose n) (i : Addr) (H : Addr → List Arm) (v : Wave (box n g)) :
    prodR v (bundle u p (branch i H)) = fan g i (fun j => prodR v (bundle u p (H j))) := by
  simp only [branch,bundle_append,bundle_step,add_right,prodR_scale,fan]

def leaves (i j k : Addr) : List Arm := [⟨i,j,k,3,0⟩,⟨i,k,j,-3,0⟩]
def back (i j : Addr) : List Arm := [⟨i,i,i,2,0⟩,⟨i,i,j,-2,0⟩]

theorem read_leaves (p : Pose n) (i j k : Addr) (v : Wave (box n g)) :
    prodR v (bundle u p (leaves i j k)) =
      3 * prodR v (twig (view p i) (view p j) (view p k) u) := by
  simp only [leaves,bundle_cons,add_right,prodR_scale,Arm.weight,Arm.spin,twig,
    LinearMap.sub_apply,mul_apply_eq_comp,sub_right]
  simp [bundle]; ring

theorem read_back (p : Pose n) (i j : Addr) (v : Wave (box n g)) :
    prodR v (bundle u p (back i j)) =
      3 * prodR v ((X (P:=box n g) (view p i)-X (P:=box n g) (view p j)+(X (P:=box n g) (view p i)-X (P:=box n g) (view p j))) u) := by
  simp only [back,bundle_cons,add_right,prodR_scale,Arm.weight,Arm.spin,scalar_eq (P:=box n g) (view p i),
    LinearMap.add_apply,LinearMap.sub_apply,one_apply_eq_self,map_add,sub_right]
  simp [bundle]; ring


end Bilayer.Dynamic.Fourth
