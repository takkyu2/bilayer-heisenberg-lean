module

public import Bilayer.Sweep.Rotation

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # Two binary masks and evaluation at the Néel vector -/

abbrev Pin := Fin 26
abbrev Chart (P : Period) := Pin ↪ Site P
def bit (i : Pin) := 2^i.val

theorem bit_test (i j : Pin) : (bit i).testBit j.val = decide (i = j) := by
  simp [bit,Nat.testBit_two_pow,Fin.val_inj]

theorem bit_and (n : ℕ) (i : Pin) : (n &&& bit i != 0) = n.testBit i.val := by
  by_cases h : n.testBit i.val = true
  · rw [h,bne_iff_ne]
    intro he
    have ht := congrArg (fun t => Nat.testBit t i.val) he
    simp [Nat.testBit_and,h,bit_test] at ht
  have ht : n &&& bit i = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : i.val = j
    · subst j; simp [Nat.testBit_and,h]
    simp [Nat.testBit_and,bit,hj]
  simp [ht,h]

def Small (y : ℕ) := ∀ j, 26 ≤ j → y.testBit j = false

theorem Small.next {y : ℕ} (h : Small y) (i : Pin) : Small (y ^^^ bit i) := by
  intro j hj
  simp [bit,Nat.testBit_xor,h j hj,show i.val ≠ j by omega]

theorem bit_exists {y h : ℕ} (hs : Small y) (hne : y &&& h ≠ y) :
    ∃ i : Pin, y.testBit i.val = true ∧ h.testBit i.val = false := by
  by_contra! hn
  apply hne
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases hj : j < 26
  · cases hy : y.testBit j
    · rfl
    have ht := hn ⟨j,hj⟩ hy
    change h.testBit j ≠ false at ht
    cases hq : h.testBit j
    · exact (ht hq).elim
    rfl
  simp [hs j (by omega)]

variable (c : Chart P)

def paint (y : ℕ) : Config P := fun j =>
  if h : ∃ i, c i = j then j.2 ^^ y.testBit h.choose.val else j.2

theorem paint_at (y : ℕ) (i : Pin) : paint c y (c i) = ((c i).2 ^^ y.testBit i.val) := by
  have h : ∃ j, c j = c i := ⟨i,rfl⟩
  rw [paint,dite_eq_left h,c.injective h.choose_spec]

theorem paint_step (y : ℕ) (i : Pin) : toggle (c i) (paint c y) = paint c (y ^^^ bit i) := by
  funext a
  by_cases h : ∃ j, c j = a
  · obtain ⟨j,rfl⟩ := h
    by_cases hij : i = j
    · subst i
      rw [toggle_at,paint_at,paint_at,Nat.testBit_xor,bit_test]
      simp
    rw [toggle_other _ (fun he => hij (c.injective he.symm)),paint_at,paint_at,
      Nat.testBit_xor,bit_test,decide_eq_false hij,Bool.xor_false]
  rw [toggle_other _ (show a ≠ c i from fun he => h ⟨i,he.symm⟩),paint,dite_eq_right h,paint,dite_eq_right h]

theorem paint_zero : paint c 0 = base P := by
  funext a; simp [paint,base]

theorem paint_eq {y : ℕ} (hy : Small y) : paint c y = base P ↔ y = 0 := by
  refine ⟨fun h => ?_,fun he => he ▸ paint_zero c⟩
  by_contra hne
  obtain ⟨i,hi,_⟩ := bit_exists (h:=0) hy (by simpa [ne_comm] using hne)
  have := congrFun h (c i)
  rw [paint_at,hi] at this
  cases hv : (c i).2 <;> simp [base,hv] at this

def Rel (A B : Op P) (b : Bool) := if b then Anti A B else Commute A B

variable {A B C : Op P} {k l : Bool}

theorem Rel.sym (h : Rel A B k) : Rel B A k := by
  cases k
  · exact (show Commute A B from h).symm
  exact (show Anti A B from h).symm

theorem Rel.mul (h : Rel A C k) (h' : Rel B C l) : Rel (A*B) C (k ^^ l) := by
  cases k <;> cases l
  · exact (show Commute A C from h).mul_left h'
  · exact (show Anti B C from h').right h
  · exact (show Anti A C from h).left h'
  · exact (show Anti A C from h).both h'

theorem Rel.right (h : Rel A B k) (h' : Rel A C l) : Rel A (B*C) (k ^^ l) :=
  (h.sym.mul h'.sym).sym

theorem Rel.scale (h : Rel A B k) (r : ℂ) : Rel A (r • B) k := by
  cases k
  · exact (show Commute A B from h).smul_right r
  show Anti A (r • B)
  rw [Anti,mul_smul_comm,smul_mul_assoc,show A*B = -(B*A) from h,smul_neg]

theorem site_rel (i j : Pin) : Rel (X (c i)) (T (c j)) (decide (i = j)) := by
  by_cases h : i = j
  · subst i; rw [decide_eq_true rfl]; exact XT_anti _
  rw [decide_eq_false h]
  exact X_T (fun he => h (c.injective he))

theorem tag_rel (i j : Pin) : Rel (T (c i)) (X (c j)) (decide (i = j)) := by
  rw [show decide (i = j) = decide (j = i) by simp [eq_comm]]
  exact (site_rel c j i).sym

end Bilayer.Sweep
