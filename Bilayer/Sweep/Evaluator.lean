module

public import Bilayer.Sweep.Words

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Sweep
open Translation Response Bilayer.Order

variable {P : Period} {n : ℕ} {g : ℝ}

open RP (Link)

/-! # Exact integer evaluation of a sequence of local rotations -/

structure Step where
  i : Pin
  j : Pin
  key : ℕ
  live : ℕ
  deriving DecidableEq

def Ready : List Step → Prop
  | [] => True
  | e::t => e.i ≠ e.j ∧ (∀ f ∈ e::t, e.live.testBit f.i.val = true ∧
    e.live.testBit f.j.val = true) ∧ Ready t

instance (l : List Step) : Decidable (Ready l) := by
  induction l with
  | nil => rw [Ready]; infer_instance
  | cons e t ih => rw [Ready]; infer_instance

structure Param where
  c : ℤ
  s : ℤ
  d : ℤ

variable (w : ℕ → Param) (a : ℕ → Angle)

def Valid : Prop := ∀ k,
    0 < (w k).d ∧ (w k).d * (a k).c = (w k).c ∧ (w k).d * (a k).s = (w k).s

def den : List Step → ℤ
  | [] => 1
  | e::t => (w e.key).d * den t

def eval : List Step → ℕ → ℕ → ℤ
  | [],_,y => if y == 0 then 1 else 0
  | e::t,x,y =>
    if y &&& e.live == y then
      let u := eval t x y
      let v := w e.key
      let o := y &&& bit e.i != 0
      if ((x &&& bit e.i != 0) ^^ (x &&& bit e.j != 0)) ^^ o then
        v.c * u + (if o then -v.s else v.s) * eval t (x ^^^ bit e.i) (y ^^^ bit e.i ^^^ bit e.j)
      else v.d * u
    else 0

def execute (c : Chart P) : List Step → Wave P
  | [] => vacuum P
  | e::t => rot (a e.key) (c e.i) (c e.j) (execute c t)

variable {w a} {c : Chart P} {l : List Step} {x y : ℕ} {r : ℝ} {A : Op P}

theorem den_pos (h : Valid w a) (l : List Step) : 0 < den w l := by
  induction l with
  | nil => simp [den]
  | cons e _ ih => exact mul_pos (h e.key).1 ih

theorem execute_off (a : ℕ → Angle) (c : Chart P) (i : Pin)
    (hoff : ∀ e ∈ l, i ≠ e.i ∧ i ≠ e.j) :
    X (c i) (execute a c l) = (spin (c i).2 : ℂ) • execute a c l := by
  induction l with
  | nil => exact X_vacuum (c i)
  | cons e t ih =>
    have h := hoff e (List.mem_cons_self ..)
    have hc : Commute (X (c i)) (edge (c e.i) (c e.j)) :=
      ((X_R (c.injective.ne h.1)).mul_right (X_T (c.injective.ne h.2))).smul_right _
    rw [execute,← mul_apply_eq_comp,(rot_comm _ hc).eq,mul_apply_eq_comp,
      ih (fun f hf => hoff f (List.mem_cons_of_mem _ hf)),map_smul]

theorem drop_dead (a : ℕ → Angle) (h : Tracks c x y r A) {b : ℕ}
    (hm : ∀ f ∈ l, b.testBit f.i.val = true ∧ b.testBit f.j.val = true)
    (he : y &&& b ≠ y) : avg (execute a c l) A = 0 := by
  obtain ⟨i,h₁,h₂⟩ := bit_exists h.small he
  have hx := (h.xt i).sym
  rw [h₁] at hx
  apply cancel_X hx (execute_off a c i ?_)
  intro f hf
  obtain ⟨hf₁,hf₂⟩ := hm f hf
  constructor <;> rintro rfl
  · exact Bool.noConfusion (h₂.symm.trans hf₁)
  · exact Bool.noConfusion (h₂.symm.trans hf₂)

theorem evaluate (ha : Valid w a) (hl : Ready l) (h : Tracks c x y r A) :
    (den w l : ℝ) * avg (execute a c l) A = (eval w l x y : ℝ) * r := by
  induction l generalizing x y r A with
  | nil =>
    rw [execute,h.base,eval,den]
    by_cases hy : y = 0 <;> simp [hy]
  | cons e t ih =>
    obtain ⟨hi,hm,ht⟩ := (show e.i ≠ e.j ∧ _ ∧ Ready t by rw [Ready] at hl; exact hl)
    obtain ⟨_,hc,hs⟩ := ha e.key
    have hne := c.injective.ne hi
    by_cases he : y &&& e.live = y
    · have ht' := h.test e.i e.j
      rw [eval,ite_eq_left (beq_iff_eq.mpr he),den,execute]
      simp only [bit_and]
      split
      next hsign =>
        rw [hsign] at ht'
        rw [rot_cross _ hne ht',Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul]
        have h₁ := ih ht h
        have h₂ := ih ht (h.advance e.i e.j)
        cases hu : y.testBit e.i.val <;> simp [hu,minus] at h₂ ⊢ <;>
          rw [← hc,← hs] <;>
          linear_combination
            (w e.key).d * (a e.key).c * h₁ + (w e.key).d * (a e.key).s * h₂
      next hsign =>
        rw [Bool.not_eq_true] at hsign
        rw [hsign] at ht'
        rw [rot_free _ hne ht',Int.cast_mul,Int.cast_mul,mul_assoc,ih ht h,mul_assoc]
    simp only [eval,beq_eq_false_iff_ne.mpr he,ite_false,Bool.false_eq_true,
      Int.cast_zero,zero_mul,drop_dead a h hm he,mul_zero]


def value (w : ℕ → Param) (l : List Step) : ℤ :=
  eval w l 3 0 - eval w l 0 3 - eval w l 3 3

theorem energy_of_steps (ha : Valid w a) (hl : Ready l)
    (h : (c 0).2 = false) (h' : (c 1).2 = true) :
    (den w l : ℝ) * (-avg (execute a c l) (X (c 0) * X (c 1))
      - avg (execute a c l) (T (c 0) * T (c 1)) + avg (execute a c l) (R (c 0) * R (c 1))) =
       (value w l : ℝ) := by
  rw [value,Int.cast_sub,Int.cast_sub,mul_add,mul_sub,mul_neg,
    evaluate ha hl (track_XX h h'),evaluate ha hl (track_TT c),
    evaluate ha hl (track_RR h h')]
  ring

def weights (z : ℕ → ℕ) (k : ℕ) : Param :=
  let b : ℤ := z k
  ⟨100000000 - b*b, 20000*b, 100000000 + b*b⟩

def knobs (z : ℕ → ℕ) (k : ℕ) := tune (z k / (10000 : ℝ))

theorem weights_valid (z : ℕ → ℕ) : Valid (weights z) (knobs z) := by
  intro k
  dsimp [weights,knobs]
  rw [tune_c,tune_s]
  push_cast
  refine ⟨by positivity,?_,?_⟩ <;>
    field_simp <;> ring

end Bilayer.Sweep
