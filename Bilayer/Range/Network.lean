module

public import Bilayer.Range.Parts

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

/-! # The six displacement types used in the extended trial -/

open Pauli.Patch (Inside q_inj)

def diamond : List Cell := [(-3,0),(-2,-1),(-2,0),(-2,1),(-1,-2),(-1,-1),(-1,0),(-1,1),(-1,2),(0,-3),(0,-2),(0,-1),(0,0),(0,1),(0,2),(0,3),(1,-2),(1,-1),(1,0),(1,1),(1,2),(2,-1),(2,0),(2,1),(3,0)]

theorem diamond_iff (v : Cell) : v ∈ diamond ↔ |v.1| + |v.2| ≤ 3 := by
  obtain ⟨x,y⟩ := v
  by_cases h : |x| ≤ 3 ∧ |y| ≤ 3
  · obtain ⟨hx,hy⟩ := h
    obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
    obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
    interval_cases x <;> interval_cases y <;> decide +kernel
  have he : (x,y) ∉ diamond := fun he => h
    ((show ∀ u ∈ diamond, |u.1| ≤ 3 ∧ |u.2| ≤ (3:ℤ) by decide) _ he)
  have := abs_nonneg x
  have := abs_nonneg y
  simp only [he,false_iff]
  omega

def label (v : Cell) : ℕ :=
  let x := |v.1|
  let y := |v.2|
  if x+y > 3 then 8 else if x+y = 0 then 1 else if x+y = 1 then 0
  else if x+y = 2 then (if x = y then 4 else 5)
  else if x = 0 ∨ y = 0 then 7 else 6

theorem label_neg (v : Cell) : label (-v) = label v := by simp [label]

def liftCode (v : Cells P) : ℕ :=
  if h : ∃ i ∈ diamond, q P i = v then label h.choose else 8

theorem liftCode_eq (hl : Large P 16) {v : Cell} (hv : Inside 8 v) :
    liftCode (q P v) = label v := by
  unfold liftCode
  split
  · rename_i h
    have hi : Inside 8 h.choose := by
      have hi := (diamond_iff _).mp h.choose_spec.1
      have := abs_nonneg h.choose.1
      have := abs_nonneg h.choose.2
      unfold Inside
      omega
    rw [q_inj (n:=8) hl hi hv h.choose_spec.2]
  · rename_i h
    have hv : v ∉ diamond := fun hm => h ⟨v,hm,rfl⟩
    rw [diamond_iff] at hv
    simp [label,lt_of_not_ge hv]

theorem liftCode_neg (hl : Large P 16) (v : Cells P) : liftCode (-v) = liftCode v := by
  by_cases h : ∃ i ∈ diamond, q P i = v
  · obtain ⟨i,hi,rfl⟩ := h
    have h₁ := (diamond_iff _).mp hi
    have h₂ : Inside 8 i := by
      have := abs_nonneg i.1
      have := abs_nonneg i.2
      unfold Inside
      omega
    have h₃ : Inside 8 (-i) := by simpa [Inside] using h₂
    rw [← map_neg,liftCode_eq hl h₂,liftCode_eq hl h₃,label_neg]
  have hh : ¬ ∃ i ∈ diamond, q P i = -v := by
    rintro ⟨i,hi,he⟩
    apply h
    exact ⟨-i, by simpa [diamond_iff] using hi, by rw [map_neg,he,neg_neg]⟩
  simp [liftCode,h,hh]

variable (z : ℕ → ℕ)

def long (P : Period) : Network P :=
  fun i j => knobs z (if i.2 = j.2 then 8 else liftCode (j.1 - i.1))

theorem off (hz : z 8 = 0) (b : Bool) :
    doubled (knobs z 8) b = 1 := by simp [doubled,knobs,tune,hz,Angle.c,Angle.s]

theorem long_symm (hl : Large P 16) (hz : z 8 = 0) : Symmetric (long z P) where
  symm i j := by
    rw [long,long,← neg_sub j.1 i.1,liftCode_neg hl]
    simp [eq_comm]
  same i j h b := by simp [long,h,off z hz]

def place (r : Cells P) (b : Bool) (v : Cell) : Site P := (r + q P v,b)

theorem place_inj (hl : Large P 16) {r : Cells P} {b : Bool} {v w : Cell}
    (hv : Inside 8 v) (hw : Inside 8 w) (he : place r b v = place r b w) : v = w :=
  q_inj (n:=8) hl hv hw (add_left_cancel (congrArg Prod.fst he))

theorem long_place (hl : Large P 16) (r : Cells P) (b : Bool) {u v : Cell}
    (hu : Inside 3 u) (hv : Inside 5 v) :
    long z P (place r b u) (place r (!b) v) = knobs z (label (v-u)) := by
  have hi : Inside 8 (v-u) := by
    simp only [Inside,Prod.fst_sub,Prod.snd_sub,abs_le] at hu hv ⊢
    omega
  simp [place,long,← map_sub,liftCode_eq hl hi]

end Bilayer.Range
