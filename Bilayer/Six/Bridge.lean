module

public import Bilayer.Six.Hook

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
namespace Reduce
variable {a b c d e f : Pin} {A B C D : Bond} {x y z : Expr}
variable {hn : 12 < side n} {hu : mass u = 1}
set_option maxHeartbeats 1800000

def inside (a b c : Pin) (A B : Bond) : Lin :=
  if ¬far a b c B then close true A a b c B
  else if ¬far a b c A then Lin.mul (-1) (close true B a b c A)
  else disconnected a b c A B

theorem inside_val (hn : 12 < side n) (hu : mass u = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A B : Bond) :
    val u (inside a b c A B) =
      readOp hn u (rod A * twist a b c * rod B) := by
  unfold inside
  split
  · rename_i h
    rw [close_val hn hu true A hab hac hbc h,mul_assoc]
    rfl
  split
  · rename_i _ h
    rw [val_mul,close_val hn hu true B hab hac hbc h,Int.cast_neg,Int.cast_one,
      neg_one_mul,mid_flip hn u hab hac hbc,mul_assoc]
    rfl
  rename_i hb ha
  rw [disconnected_val hn hu hab hac hbc (not_not.mp ha) (not_not.mp hb),
    (far_commutes hab hac hbc (not_not.mp ha)).eq]

def outside (a b c : Pin) (A B : Bond) : Lin :=
  if far a b c A then inside a b c A B else close false B a b c A

theorem outside_val (hn : 12 < side n) (hu : mass u = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (A B : Bond) :
    val u (outside a b c A B) =
      readOp hn u (twist a b c * rod A * rod B) := by
  unfold outside
  split
  · rename_i h
    rw [inside_val hn hu hab hac hbc,(far_commutes hab hac hbc h).eq]
  rename_i h
  exact close_val hn hu false B hab hac hbc h

def sandwich (s : Bool) (A B : Bond) (x : Expr) :=
  if s then rod A * x * rod B else x * rod A * rod B

def slot (s : Bool) (A B C : Bond) : Lin :=
  if s then three A C B else three C A B

def joint (s : Bool) (A B : Bond) (a b c : Pin) : Lin :=
  if a=b then Lin.mul 3 (slot s A B (a,c))
  else if a=c then Lin.mul 3 (slot s A B (a,b))
  else if b=c then Lin.diff (Lin.mul 3 (pair A B)) (Lin.mul 2 (slot s A B (a,b)))
  else slot s A B (b,c) ++ if s then inside a b c A B else outside a b c A B

theorem parallel (hab : a ≠ b) :
    rod (a,b) * rod (a,b) = 1+1+1 - (rod (a,b)+rod (a,b)) := by
  funext P i
  apply LinearMap.ext
  intro v
  exact scalar_square (i.injective.ne hab) v

theorem joint_val (hn : 12 < side n) (hu : mass u = 1)
    (s : Bool) (A B : Bond) (a b c : Pin) :
    val u (joint s A B a b c) =
      readOp hn u (sandwich s A B (rod (a,b) * rod (a,c))) := by
  unfold joint
  split
  · subst b
    cases s <;> simp only [slot,sandwich,Bool.false_eq_true,↓reduceIte,
      val_mul,Int.cast_ofNat,three_val hn hu,loop,add_mul,mul_add,one_mul,
      read_add,mul_assoc] <;> ring
  split
  · subst c
    cases s <;> simp only [slot,sandwich,Bool.false_eq_true,↓reduceIte,
      val_mul,Int.cast_ofNat,three_val hn hu,loop,add_mul,mul_add,mul_one,
      read_add,mul_assoc] <;> ring
  split
  · rename_i h _ _
    subst c
    rw [parallel h]
    cases s <;> simp only [slot,sandwich,Bool.false_eq_true,↓reduceIte,val_diff,
      val_mul,Int.cast_ofNat,pair_val hn hu,three_val hn hu,sub_mul,mul_sub,
      add_mul,mul_add,one_mul,mul_one,read_add,read_sub,mul_assoc] <;> ring
  rename_i hab hac hbc
  have he : rod (a,b) * rod (a,c) = rod (b,c) + twist a b c := by rw [twist_eq]; abel
  rw [he]
  cases s <;> simp only [slot,sandwich,Bool.false_eq_true,↓reduceIte,val_append,
    inside_val hn hu hab hac hbc,outside_val hn hu hab hac hbc,three_val hn hu,
    add_mul,mul_add,read_add,mul_assoc]


end Reduce
end Bilayer.Dynamic.Six
