module

public import Bilayer.Dynamic.Representatives

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Integer combinations of monomials in the rung ratio -/

abbrev Term := ℕ × ℕ × ℤ
abbrev Lin := List Term

namespace Lin

def val (u : Wave (box n g)) (L : Lin) :=
  (L.map fun t => obs u t.1 * g^t.2.1 * t.2.2).sum

def c (j : ℕ) (a : ℤ := 1) : Lin := [(j,0,a)]

def mul (a : ℤ) (L : Lin) : Lin :=
  if a = 0 then [] else L.map fun t => (t.1,t.2.1,a*t.2.2)
def diff (L K : Lin) := L ++ mul (-1) K
def shift (L : Lin) : Lin := L.map fun t => (t.1,t.2.1+1,t.2.2)

variable {u : Wave (box n g)}

@[simp] theorem val_nil : val u [] = 0 := by simp [val]

theorem val_cons (t : Term) (L : Lin) :
    val u (t::L) = obs u t.1 * g^t.2.1 * t.2.2 + val u L := by simp [val]

@[simp] theorem val_c (j : ℕ) (a : ℤ) : val u (c j a) = obs u j * a := by simp [val,c]

@[simp] theorem val_append (K L : Lin) : val u (K++L) = val u K + val u L := by simp [val]

@[simp] theorem val_mul (a : ℤ) (L : Lin) : val u (mul a L) = a * val u L := by
  by_cases h : a = 0
  · simp [mul,h]
  induction L with
  | nil => simp [mul,h]
  | cons t s ih =>
    rw [val_cons,mul_add,← ih]
    simp only [mul,ite_eq_right h,List.map_cons,val_cons,Int.cast_mul]; ring

@[simp] theorem val_diff (K L : Lin) : val u (diff K L) = val u K - val u L := by
  simp [diff,sub_eq_add_neg]

@[simp] theorem val_shift (L : Lin) : val u (shift L) = g * val u L := by
  induction L with
  | nil => simp [shift]
  | cons t s ih =>
    rw [val_cons,mul_add,← ih]
    simp only [shift,List.map_cons,val_cons,pow_succ]; ring

def s (i j : Addr) : Lin := if i=j then c 0 3 else c (lineKey i j)

@[simp] theorem val_s (hu : mass u = 1) (i j : Addr) : val u (s i j) = S u i j := by
  rw [s]
  split
  next h => rw [h,S_same hu]; simp
  next => simp [obs_line]

def shared (i j l : Addr) : Lin :=
  if j = l then diff (c 0 3) (mul 2 (s i j)) else s j l

theorem val_shared (hn : 12 < side n) (hu : mass u = 1) {i j l : Addr}
    (hi : Near i) (hj : Near j) (hl : Near l) (h : i ≠ j) (t : i ≠ l) :
    val u (shared i j l) = F u i j i l := by
  rw [shared]
  split
  next e => rw [← e,F_self hn hu hi hj h]; simp [hu]
  next e => rw [val_s hu,F_share hn u hi hj hl h t e]

def near (i : Addr) : Bool :=
  decide (|i.1.1| ≤ 6 ∧ |i.1.2| ≤ 6)

theorem near_eq {i : Addr} : near i = true ↔ Near i := by simp [near,Near,Pauli.Patch.Inside]

def f (i j k l : Addr) : Lin :=
  if near i && near j && near k && near l then
    if i=j then mul 3 (s k l)
    else if k=l then mul 3 (s i j)
    else if i=k then shared i j l
    else if j=k then shared j i l
    else if i=l then shared i j k
    else if j=l then shared j i k
    else c (jointKey i j k l)
  else c (jointKey i j k l)

@[simp] theorem val_f (hn : 12 < side n) (hu : mass u = 1) (i j k l : Addr) :
    val u (f i j k l) = F u i j k l := by
  rw [f]
  split
  next a =>
    simp only [Bool.and_eq_true,near_eq] at a
    obtain ⟨⟨⟨hi,hj⟩,hk⟩,hl⟩ := a
    split
    next e => rw [e,F_same]; simp [hu]
    next h =>
      split
      next e => rw [e,F_comm,F_same]; simp [hu]
      next t =>
        split
        next e => subst k; exact val_shared hn hu hi hj hl h t
        next =>
          split
          next e => subst k; rw [F_left]; exact val_shared hn hu hj hi hl (Ne.symm h) t
          next =>
            split
            next e => subst l; rw [F_right]; exact val_shared hn hu hi hj hk h (Ne.symm t)
            next =>
              split
              next e =>
                subst l; rw [F_left,F_right]; exact val_shared hn hu hj hi hk (Ne.symm h) (Ne.symm t)
              next => simp [obs_joint]
  next => simp [obs_joint]

end Lin
end Bilayer.Dynamic
