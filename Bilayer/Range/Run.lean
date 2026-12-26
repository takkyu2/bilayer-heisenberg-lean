module

public import Bilayer.Range.Codes
public import Bilayer.Range.Joined

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

variable {c : Chart P} {x y : ℕ} {r : ℝ} {A : Op P}

variable {a : Atlas} {z : ℕ → ℕ} {H : Plate} {o : Cells P} {l : List Step}

/-! # The last nine rotations, in the integer and physical representations -/

def run (z : ℕ → ℕ) (H : Plate) : List Step → ℕ → ℕ → ℤ
  | [],x,y => pulseVal z H x y
  | e::t,x,y =>
    let u := run z H t x y
    let v := weights z e.key
    let o := y &&& bit e.i != 0
    if ((x &&& bit e.i != 0) ^^ (x &&& bit e.j != 0)) ^^ o then
      v.c * u + (if o then -v.s else v.s) * run z H t (x ^^^ bit e.i) (y ^^^ bit e.i ^^^ bit e.j)
    else v.d * u

def valueInt (z : ℕ → ℕ) (b : Bool) : ℤ :=
  let f := run z (plate b) (outer b)
  f 3 0 - f 0 3 - f 3 3

def priceInt (z : ℕ → ℕ) (b : Bool) : ℤ :=
  divisor z (plate b) * den (weights z) (outer b)

theorem priceInt_pos (z : ℕ → ℕ) (b : Bool) : 0 < priceInt z b :=
  mul_pos (divisor_pos ..) (den_pos (weights_valid z) _)

def Beats (z : ℕ → ℕ) (j m : ℕ) (b : Bool) : Prop :=
  2 * (j:ℤ) * m * priceInt z b ≤ 100000000 * valueInt z b

instance (z : ℕ → ℕ) (j m : ℕ) (b : Bool) : Decidable (Beats z j m b) := by
  unfold Beats; infer_instance

def Proven (z : ℕ → ℕ) (e t : ℕ) : Prop := z 8 = 0 ∧ Beats z 1 e false ∧ Beats z 4 t true

def act (z : ℕ → ℕ) (c : Chart P) : List Step → Wave P
  | [] => trial (envelope (long z P))
  | e::t => rot (knobs z e.key) (c e.i) (c e.j) (act z c t)

def Walk (H : Plate) (l : List Step) :=
  ∀ e ∈ l, e.i ≠ e.j ∧ e.i ∈ H.right ∧ e.j ∈ H.left

instance (H : Plate) (l : List Step) : Decidable (Walk H l) := by unfold Walk; infer_instance

theorem walk_outer (b : Bool) : Walk (plate b) (outer b) := by cases b <;> decide +kernel

theorem active_start (b : Bool) :
    Active (plate b) 3 0 ∧ Active (plate b) 0 3 ∧ Active (plate b) 3 3 := by
  cases b <;> decide +kernel

theorem Active.next (h : Active H x y) {i j : Pin} (hi : i ∈ H.right) (hj : j ∈ H.left) :
    Active H (x ^^^ bit i) (y ^^^ bit i ^^^ bit j) := by
  intro k hl hr
  have hi' : i ≠ k := by rintro rfl; exact hr hi
  have hj' : j ≠ k := by rintro rfl; exact hl hj
  simp [Nat.testBit_xor,bit_test,hi',hj',(h k hl hr).1,(h k hl hr).2]

theorem run_eq (h : Laid a c o) (hs : H.Sound a) (hw : Large P 16) (hz : z 8 = 0)
    (hl : Walk H l) (ha : Active H x y) (hm : Masked c x y r A) :
    (divisor z H : ℝ) * (den (weights z) l:ℝ) * avg (act z c l) A = (run z H l x y:ℝ) * r := by
  induction l generalizing x y r A with
  | nil =>
    rw [act,den,run,Int.cast_one,mul_one,from_mask h hs hw hz ha hm,mul_comm]
  | cons e t ih =>
    obtain ⟨hi,he,hj⟩ := hl e List.mem_cons_self
    have ht : Walk H t := fun f hf => hl _ (List.mem_cons_of_mem e hf)
    obtain ⟨_,hc,hs'⟩ := weights_valid z e.key
    have hne := c.injective.ne hi
    have ht' := hm.track.test e.i e.j
    rw [run,den,act]
    simp only [bit_and]
    split
    next hsign =>
      rw [hsign] at ht'
      rw [rot_cross _ hne ht',Int.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul]
      have h₁ := ih ht ha hm
      have h₂ := ih ht (ha.next he hj) (hm.advance e.i e.j)
      cases hu : y.testBit e.i.val <;> simp [hu,minus] at h₂ ⊢ <;>
        rw [← hc,← hs'] <;>
        linear_combination
          (weights z e.key).d * (knobs z e.key).c * h₁ +
          (weights z e.key).d * (knobs z e.key).s * h₂
    next hsign =>
      rw [Bool.not_eq_true] at hsign
      rw [hsign] at ht'
      rw [rot_free _ hne ht',Int.cast_mul,Int.cast_mul]
      linear_combination (weights z e.key).d * ih ht ha hm

end Bilayer.Range
