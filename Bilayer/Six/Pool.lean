module

public import Bilayer.Six.Orbit
public import Bilayer.Dynamic.Collect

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

/-! Exact sums of integer coefficient lists for the enlarged alphabet.
The fuel controls only merging work. Even exhaustion retains every term. -/

open Lin (placeTerm compact)

theorem val_place (a : Term) (L : Lin) :
    val u (placeTerm a L) = name u a.1 * g^a.2.1 * a.2.2 + val u L := by
  induction L with
  | nil => rw [placeTerm,val_cons]
  | cons b L ih =>
    rw [placeTerm,val_cons]
    split
    next h =>
      rw [val_cons,Int.cast_add,h.1,h.2,mul_add,add_assoc]
    next =>
      split
      · rw [val_cons,val_cons]
      · rw [val_cons,ih]; abel

@[simp] theorem val_compact (L : Lin) : val u (compact L) = val u L := by
  unfold compact
  have hh (A : Lin) : val u (A.filter fun t => decide (t.2.2 ≠ 0)) = val u A := by
    induction A with
    | nil => rfl
    | cons a A ih =>
      by_cases ha : a.2.2 = 0 <;> simp [ha,val_cons] <;> simpa using ih
  rw [hh]
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.foldr_cons,val_place,ih,val_cons]

def plusRows : ℕ → Lin → Lin → Lin
  | 0, A, B => A ++ B
  | _+1, [], B => B
  | _+1, A, [] => A
  | k+1, a::A, b::B =>
    if a.1 = b.1 ∧ a.2.1 = b.2.1 then
      let c := a.2.2 + b.2.2
      if c = 0 then plusRows k A B else (a.1,a.2.1,c) :: plusRows k A B
    else if a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.1 < b.2.1 then a :: plusRows k A (b::B)
         else b :: plusRows k (a::A) B

theorem plusRows_val (k : ℕ) (A B : Lin) :
    val u (plusRows k A B) = val u A + val u B := by
  induction k generalizing A B with
  | zero => rw [plusRows,val_append]
  | succ k ih =>
    cases A with
    | nil => simp [plusRows]
    | cons a A =>
      cases B with
      | nil => simp [plusRows]
      | cons b B =>
        rw [plusRows,val_cons,val_cons]
        split
        · rename_i h
          dsimp only
          split
          · rename_i hz
            have hc : (a.2.2:ℝ) + b.2.2 = 0 := by exact_mod_cast hz
            rw [ih,h.1,h.2,eq_neg_of_add_eq_zero_left hc]
            ring
          rw [val_cons,ih]
          simp only [Int.cast_add,h.1,h.2]; ring
        split <;> rw [val_cons,ih] <;> simp only [val_cons] <;> ring

def halve : List Lin → List Lin
  | A::B::s => plusRows (A.length+B.length) A B :: halve s
  | [] => []
  | [A] => [A]

theorem halve_val (s : List Lin) :
    val u (halve s).flatten = val u s.flatten := by
  induction s using halve.induct with
  | case1 A B s ih => simp only [halve,List.flatten_cons,val_append,plusRows_val,ih,add_assoc]
  | case2 => rfl
  | case3 a => rfl

def pool : ℕ → List Lin → Lin
  | 0,s => s.flatten
  | k+1,s => pool k (halve s)

theorem pool_val (k : ℕ) (s : List Lin) :
    val u (pool k s) = val u s.flatten := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [pool,ih,halve_val]

def summarized (A B : List Arm) :=
  pool 7 (A.map fun r =>
    pool 7 (B.map fun s => compact (times r (times s (localRow r s)))))

theorem summarized_val (A B : List Arm) :
    val u (summarized A B) = val u (sparseEnergy A B) := by
  unfold summarized
  rw [pool_val]
  induction A with
  | nil => rfl
  | cons r A ih =>
    simp only [sparseEnergy,List.flatMap_cons,List.map_cons,List.flatten_cons,val_append,
      pool_val] at ih ⊢
    rw [ih]
    congr 1
    clear ih
    induction B with
    | nil => rfl
    | cons s B ih =>
      simp only [List.map_cons,List.flatten_cons,List.flatMap_cons,val_append,val_compact,ih]

theorem summarized_five (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (hx : Close 6 a) :
    val u (summarized (leftArms a) (rightArms a)) = 6912 * around u 5 a := by
  rw [summarized_val]
  exact orbit5_val hn hg hu hx

end Bilayer.Dynamic.Six
