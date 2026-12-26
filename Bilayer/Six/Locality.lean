module

public import Bilayer.Six.Energy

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

/-- For commuting probes only the edges meeting both probes contribute.
This is a real-part identity, with no factorization of the state. -/
def IsRealAdjoint (A : Op P) := ∀ v w, prodR (A v) w = prodR v (A w)

theorem skew_zero {A B C : Op P} (ha : IsRealAdjoint A) (hb : IsRealAdjoint B)
    (hc : IsRealAdjoint C) (hab : Commute A B) (hac : Commute A C) (v : Wave P) :
    prodR (A v) (comm C B v) = 0 := by
  rw [comm,LinearMap.sub_apply,sub_right,sub_eq_zero]
  change prodR (A v) (C (B v)) = prodR (A v) (B (C v))
  rw [← hc,← mul_apply_eq_comp,hac.symm.eq,mul_apply_eq_comp,
    ← hb,← mul_apply_eq_comp,hab.symm.eq,mul_apply_eq_comp,ha,prodR_comm]

def simple {α : Type} (i a b : α) := a = b ∨ (i ≠ a ∧ i ≠ b)

theorem simple.adjoint {i a b : Site P} (h : simple i a b) :
    IsRealAdjoint (X i * scalar a b) := by
  have h₁ : Commute (X i) (scalar a b) := by
    rcases h with rfl|h
    · rw [scalar_eq]
      exact ((Commute.one_right _).add_right (Commute.one_right _)).add_right (Commute.one_right _)
    exact quiet_scalar h.1 h.2
  intro v w
  rw [mul_apply_eq_comp,X_adj,scalar_adj,← mul_apply_eq_comp,h₁.eq]

def apart {α : Type} (i a b j c d : α) : Prop :=
  (i ≠ j ∧ i ≠ c ∧ i ≠ d) ∧ (a ≠ j ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ j ∧ b ≠ c ∧ b ≠ d)

theorem apart.commutes {i a b j c d : Site P} (h : apart i a b j c d) :
    Commute (X i * scalar a b) (X j * scalar c d) := by
  have hh : Commute (scalar a b) (scalar c d) := by
    by_cases he : a = b
    · subst b
      rw [scalar_eq]
      exact ((Commute.one_left _).add_left (Commute.one_left _)).add_left (Commute.one_left _)
    exact commute_apart he h.2.1.2.1.symm h.2.2.2.1.symm h.2.1.2.2.symm h.2.2.2.2.symm
  exact ((X_X i j).mul_right (quiet_scalar h.1.2.1 h.1.2.2)).mul_left
    ((quiet_scalar h.2.1.1.symm h.2.2.1.symm).symm.mul_right hh)

def misses {α : Type} (i a b x y : α) : Prop :=
  (i ≠ x ∧ i ≠ y) ∧ (a ≠ x ∧ a ≠ y) ∧ (b ≠ x ∧ b ≠ y)

theorem misses.commutes {i a b x y : Site P} (h : misses i a b x y) :
    Commute (X i * scalar a b) (perm x y) := by
  apply Commute.symm
  rw [Commute,SemiconjBy,← mul_assoc,perm_X,mul_assoc,scalar_move,
    Equiv.swap_apply_of_ne_of_ne h.1.1 h.1.2,Equiv.swap_apply_of_ne_of_ne h.2.1.1 h.2.1.2,
    Equiv.swap_apply_of_ne_of_ne h.2.2.1 h.2.2.2,mul_assoc]

theorem switch_vanish (v : Wave P) {i a b j c d x y : Site P}
    (hr : simple i a b) (hs : simple j c d) (h : apart i a b j c d) (hm : misses i a b x y) :
    switch v i a b j c d x y = 0 := by
  rw [switch,weighted,← mul_apply_eq_comp,skew_zero hr.adjoint hs.adjoint (perm_adj x y)
    h.commutes hm.commutes, mul_zero]

end Bilayer.Dynamic.Six
