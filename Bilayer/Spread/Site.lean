module

public import Bilayer.Reduction.Compare

/-! Locality with a test weight on each projected rung. -/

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


/-- A local polynomial commutes with any matrix which commutes with its generators. -/
def Based (S : Finset (Vertex n)) (A : Op (Vertex n)) : Prop :=
  ∀ B : Op (Vertex n), (∀ i ∈ S, ∀ b, Commute B (ladder i b)) → Commute B A

theorem Based.sites (h : Based S A) : Strand.OnSites S A := by
  intro j hj b
  exact h _ (fun i hi t => ladder_commute (show j ≠ i from fun e => hj (e.symm ▸ hi)) b t)

theorem spin_based (i : Vertex n) (c : Dye) : Based {i} (spin i c) := by
  intro B hb
  have h := hb i (mem_singleton_self _)
  cases c
  · exact ((h false).add_right (h true)).smul_right _
  · exact (((h false).sub_right (h true)).smul_right _).smul_right _
  exact ((h true).mul_right (h false)).sub_right ((h false).mul_right (h true))

theorem Based.next (h : Based S A) (e : Bond n) (z : ℂ) :
    Based (insert (firstSite e) (insert (lastSite e) S)) (z • adOp (Bilayer.Pole.term e) A) := by
  intro B hb
  have hA := h B fun j hj => hb j (mem_insert_of_mem (mem_insert_of_mem hj))
  have hB := Bilayer.Pole.joint_comm (hb _ (mem_insert_self _ _))
    (hb (lastSite e) (mem_insert_of_mem (mem_insert_self _ _)))
  exact ((hB.mul_right hA).sub_right (hA.mul_right hB)).smul_right _

theorem Based.separate {T : Finset (Vertex n)} (h : Based S A) (b : Based T B)
    (hs : ∀ i ∈ S, ∀ j ∈ T, i.1 ≠ j.1) : Commute A B := by
  exact b A fun j hj v => (h.sites j (fun hi => hs j hi j hj rfl) v).symm

/-- Homogeneity is not required. We apply local estimates to the scaled operator itself. -/
structure Test (n : ℕ) where
  eval : Op (Vertex n) → ℝ
  zero : eval 0 = 0
  add : ∀ A B, eval (A+B) ≤ eval A + eval B

variable {P : Test n} {f : Rung n → ℕ}

def mass (f : Rung n → ℕ) (S : Finset (Vertex n)) : ℝ :=
  ∑ i ∈ S, (f i.1:ℝ)

theorem mass_nn (f : Rung n → ℕ) (S : Finset (Vertex n)) : 0 ≤ mass f S :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem mass_insert (f : Rung n → ℕ) (S : Finset (Vertex n)) (i : Vertex n) :
    mass f (insert i S) ≤ mass f S + f i.1 := by
  by_cases h : i ∈ S
  · rw [insert_eq_of_mem h]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [mass,mass,sum_insert h,add_comm]

def Price (P : Test n) (m : ℕ) (R : ℝ) (f : Rung n → ℕ) : Prop :=
  ∀ ⦃S : Finset (Vertex n)⦄ ⦃A : Op (Vertex n)⦄, S.card ≤ m → Based S A →
    P.eval A ≤ R * ‖A‖ * mass f S

theorem Test.sum {ι : Type} (P : Test n) (T : Finset ι) (F : ι → Op (Vertex n)) :
    P.eval (∑ i ∈ T, F i) ≤ ∑ i ∈ T, P.eval (F i) := by
  induction T using Finset.induction_on with
  | empty => simp [P.zero]
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (P.add _ _).trans (add_le_add le_rfl ih)

def Test.pull (P : Test n) (A : Op (Vertex n)) : Test n where
  eval B := P.eval (adOp A B)
  zero := by simp [adOp,P.zero]
  add B C := by rw [ad_linear]; exact P.add _ _

theorem Price.seed (hP : Price P 1 R f) (hr : 0 ≤ R) (i : Vertex n) (c : Dye) :
    P.eval (spin i c) ≤ R * f i.1 := by
  have h := hP (by simp : ({i} : Finset _).card ≤ 1) (spin_based i c)
  rw [mass,sum_singleton] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right hr (seed_pack i c).le) (Nat.cast_nonneg _))

end XY.Square.Layers.Sheet.Spread
