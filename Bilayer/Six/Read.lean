module

public import Bilayer.Six.Keys

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-! A common integer form. Even indices refer to the two- and four-point
tables, odd indices to the six-point table. -/

def name (u : Wave (box n g)) (j : ℕ) :=
  if j%2=0 then obs u (j/2) else read u (j/2)

@[simp] theorem name_short (u : Wave (box n g)) (j : ℕ) :
    name u (2*j) = obs u j := by simp [name]

@[simp] theorem name_long (u : Wave (box n g)) (j : ℕ) :
    name u (2*j+1) = read u j := by
  rw [name,if_neg (by omega),show (2*j+1)/2=j from by omega]

def revive (l : Lin) : Lin := l.map fun t => (2*t.1,t.2)

def val (u : Wave (box n g)) (L : Lin) :=
  (L.map fun t => name u t.1 * g^t.2.1 * t.2.2).sum

@[simp] theorem val_revive (u : Wave (box n g)) (l : Lin) :
    val u (revive l) = Lin.val u l := by
  simp [revive,val,Lin.val,Function.comp_def]

section
open Lin hiding val val_append val_nil val_cons val_c val_mul val_diff val_shift
@[simp] theorem val_nil : val u [] = 0 := by simp [val]

theorem val_cons (t : Term) (L : Lin) :
    val u (t::L) = name u t.1 * g^t.2.1 * t.2.2 + val u L := by simp [val]

@[simp] theorem val_c (j : ℕ) (a : ℤ) : val u (Lin.c j a) = name u j * a := by simp [val,Lin.c]

@[simp] theorem val_append (K L : Lin) : val u (K++L) = val u K + val u L := by simp [val]

@[simp] theorem val_mul (a : ℤ) (L : Lin) : val u (mul a L) = a * val u L := by
  by_cases h : a = 0
  · simp [mul,h]
  induction L with
  | nil => simp [mul,h]
  | cons t s ih =>
    rw [val_cons,mul_add,← ih]
    simp only [mul,ite_eq_right h,List.map_cons,val_cons,Int.cast_mul]; ring

@[simp] theorem val_diff (K L : Lin) : val u (Lin.diff K L) = val u K - val u L := by
  simp [Lin.diff,sub_eq_add_neg]

@[simp] theorem val_shift (L : Lin) : val u (Lin.shift L) = g * val u L := by
  induction L with
  | nil => simp [Lin.shift]
  | cons t s ih =>
    rw [val_cons,mul_add,← ih]
    simp only [Lin.shift,List.map_cons,val_cons,pow_succ]; ring

end

theorem val_times (r : Arm) (A : Lin) : val u (Fourth.times r A) = r.weight g * val u A := by
  induction A with
  | nil => simp [Fourth.times]
  | cons a A ih =>
    rw [val_cons,mul_add,← ih]
    simp only [Fourth.times,List.map_cons,val_cons,Arm.weight,Int.cast_mul,pow_add]
    ring

end Bilayer.Dynamic.Six
