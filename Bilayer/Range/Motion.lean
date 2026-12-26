module

public import Bilayer.Range.Basis

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep

variable {P : Period} {n : ℕ} {g : ℝ}

/-! # Action of physical single-site operators in the plane basis -/

theorem split_plane (i : Site P) (k σ : Config P) :
    plane k σ = factor i.2 (k i) (σ i) *
      ∏ j ∈ univ.erase i, factor j.2 (k j) (σ j) :=
  (mul_prod_erase _ (fun j : Site P => factor j.2 (k j) (σ j)) (mem_univ i)).symm

theorem plane_X (i : Site P) (k : Config P) :
    X i (plane k) = (spin i.2 : ℂ) • plane (toggle i k) := by
  funext σ
  rw [X_apply,Pi.smul_apply,smul_eq_mul,split_plane i,split_plane i (toggle i k)]
  have e : (∏ j ∈ univ.erase i, factor j.2 (toggle i k j) (σ j)) =
      ∏ j ∈ univ.erase i, factor j.2 (k j) (σ j) :=
    prod_congr rfl fun j hj => by simp [toggle,(mem_erase.mp hj).1]
  rw [e,← mul_assoc,← mul_assoc,show toggle i k i = !(k i) by simp [toggle]]
  congr 1
  cases i.2 <;> cases k i <;> cases σ i <;> simp [spin,factor,phase,pm]

def stepT (i : Site P) (k : Config P) := if i.2 then k else toggle i k

theorem plane_T (i : Site P) (k : Config P) :
    T i (plane k) = (phase i.2 * pm (k i)) • plane (stepT i k) := by
  funext σ
  rw [T_apply,Pi.smul_apply,smul_eq_mul,split_plane i,split_plane i (stepT i k)]
  have e : (∏ j ∈ univ.erase i, factor j.2 (k j) (toggle i σ j)) =
      ∏ j ∈ univ.erase i, factor j.2 (stepT i k j) (σ j) := by
    refine prod_congr rfl fun j hj => ?_
    unfold stepT
    split <;> simp [toggle,(mem_erase.mp hj).1]
  rw [e,← mul_assoc,show toggle i σ i = !(σ i) by simp [toggle]]
  congr 1
  cases hb : i.2 <;> simp [stepT,hb,toggle] <;>
    cases k i <;> cases σ i <;> simp [factor,phase,pm]

def shifted (c : Chart P) (x y : ℕ) (k : Config P) : Config P :=
  fun s => if h : ∃ j, c j = s then
    k s ^^ x.testBit h.choose.val ^^ ((!s.2) && y.testBit h.choose.val) else k s

theorem shifted_at (c : Chart P) (x y : ℕ) (k : Config P) (j : Pin) :
    shifted c x y k (c j) =
      (k (c j) ^^ x.testBit j.val ^^ ((!(c j).2) && y.testBit j.val)) := by
  have h : ∃ u, c u = c j := ⟨j,rfl⟩
  rw [shifted,dite_eq_left h,c.injective h.choose_spec]

theorem shifted_off (c : Chart P) (x y : ℕ) (k : Config P) (s : Site P)
    (hs : ¬ ∃ j, c j = s) : shifted c x y k s = k s := by
  rw [shifted,dite_eq_right hs]

def charge (c : Chart P) (y : ℕ) (k : Config P) : ℂ :=
  ∏ i : Pin, if y.testBit i.val then phase (c i).2 * pm (k (c i)) else 1

def Motion (c : Chart P) (x y : ℕ) (r : ℝ) (A : Op P) : Prop :=
  ∀ k, A (plane k) = ((r:ℂ) * charge c y k) • plane (shifted c x y k)

end Bilayer.Range
