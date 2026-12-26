module

public import Bilayer.Spread.Pass

/-! Bound a commutator by the overlap of two distributions of local terms. -/

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Matrix
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Sheet.Spread
open Bilayer (Rung)
open Bilayer.Pole (Vertex Bond operator amount firstSite lastSite)
open Bilayer.Layer (startOf)
open Dots (Dye)
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 900000
variable {w : World} {n m k l : ℕ} {g R : ℝ}
variable {A B : Op (Vertex n)} {S : Finset (Vertex n)}


def charge (A B : Op (Vertex n)) := ‖adOp A B‖/2

theorem charge_symm (A B : Op (Vertex n)) : charge A B = charge B A := by
  rw [charge,charge,adOp,adOp,norm_sub_rev]

theorem charge_le (A B : Op (Vertex n)) : charge A B ≤ ‖A‖ * ‖B‖ := by
  rw [charge,adOp]
  have hm := (norm_sub_le (A*B) (B*A)).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))
  linarith only [hm]

def hold (A : Op (Vertex n)) : Test n where
  eval := charge A
  zero := by simp [charge,adOp]
  add B C := by
    rw [charge,charge,charge,ad_linear,← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num)

def mark {X : Type} [DecidableEq X] (y x : X) : ℕ := if x=y then 1 else 0

def allMarks (S : Finset (Vertex n)) (x : Rung n) := ∑ i ∈ S, mark i.1 x

theorem meets {T : Finset (Vertex n)} {i j : Vertex n} (hi : i ∈ S) (hj : j ∈ T)
    (h : i.1 = j.1) : 1 ≤ mass (allMarks S) T := by
  have ht' : 1 ≤ allMarks S j.1 := by
    rw [allMarks,← show mark i.1 j.1 = 1 by simp only [mark,h,ite_true]]
    exact single_le_sum (f:=fun x : Vertex n => mark x.1 j.1)
      (fun _ _ => Nat.zero_le _) hi
  have he : (1:ℝ) ≤ (allMarks S j.1:ℝ) := by
    exact Nat.one_le_cast.mpr ht'
  unfold mass
  exact he.trans (single_le_sum (f:=fun x : Vertex n => (allMarks S x.1:ℝ))
    (fun _ _ => Nat.cast_nonneg _) hj)

theorem Based.price (ha : Based S A) (m : ℕ) : Price (hold A) m ‖A‖ (allMarks S) := by
  intro T B _ hb
  change charge A B ≤ _
  by_cases he : ∀ i ∈ S, ∀ j ∈ T, i.1 ≠ j.1
  · rw [charge,adOp,(ha.separate hb he).eq,sub_self,norm_zero,zero_div]
    exact mul_nonneg (by positivity) (mass_nn ..)
  push Not at he
  obtain ⟨i,hi,j,hj,h⟩ := he
  exact (charge_le A B).trans (le_mul_of_one_le_right (by positivity) (meets hi hj h))

section
variable {X I : Type} [Add X] [Sub X] (a b : X) (s : Finset I)

theorem walk_sum (k : ℕ) (F : I → X → ℕ) (x : X) :
    walk a b k (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, walk a b k (F i) x := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    have he : move a b (k+1) (fun y => ∑ i ∈ s, F i y) =
        fun y => ∑ i ∈ s, move a b (k+1) (F i) y := by
      funext y
      simp only [move,mul_sum,sum_add_distrib,mul_add]
    simp only [walk,he,ih]

theorem marked_sum (k : ℕ) (F : I → X → ℕ) (x : X) :
    marked a b k (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, marked a b k (F i) x := by
  induction k generalizing F with
  | zero => simp [marked]
  | succ k ih =>
    have he : move a b (k+1) (fun y => ∑ i ∈ s, F i y) =
        fun y => ∑ i ∈ s, move a b (k+1) (F i) y := by
      funext y
      simp only [move,mul_sum,sum_add_distrib,mul_add]
    have hv : stay (k+1) (fun y => ∑ i ∈ s, F i y) =
        fun y => ∑ i ∈ s, stay (k+1) (F i) y := by
      funext y
      simp only [stay,mul_sum]
    simp only [marked,he,hv,ih,walk_sum,sum_add_distrib]
end

theorem hold_pass (hn : 0 < n) (ht : g ≤ 0.001) (j : Vertex n) (c : Dye) (l m : ℕ) :
    Price (hold (col g j c l)) m (1/1000^l) (fun x => run n l (mark x) j.1) := by
  intro S A _ h
  change charge _ A ≤ _
  rw [charge_symm]
  have hn' := (h.price (l+1)).pass (norm_nonneg _) hn ht j c
  unfold allMarks run at hn'
  rw [walk_sum] at hn'
  rw [mass,← Nat.cast_sum]
  refine hn'.trans (le_of_eq ?_)
  unfold run
  ring

theorem hold_diff (hn : 0 < n) (hg : 0 ≤ g) (ht : g ≤ 0.001) (j : Vertex n) (c : Dye) (l m : ℕ) :
    Price (hold (col g j c l - col 0 j c l)) m (g/1000^l) (fun x => diff n l (mark x) j.1) := by
  intro S A _ h
  change charge _ A ≤ _
  rw [charge_symm]
  have hn' := (h.price (l+1)).difference (norm_nonneg _) hn hg ht j c
  unfold allMarks diff at hn'
  rw [marked_sum] at hn'
  rw [mass,← Nat.cast_sum]
  refine hn'.trans (le_of_eq ?_)
  unfold diff
  ring

end XY.Square.Layers.Sheet.Spread
