module

public import Bilayer.Block.Sector

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # A real linear combination of site permutations -/

abbrev Motion (P : Period) := Equiv.Perm (Site P)
abbrev Plan (P : Period) := List (ℤ × Motion P)

def motion (e : Motion P) : Mat P :=
  Matrix.of fun σ τ => if σ ∘ e = τ then 1 else 0

theorem motion_mul (e : Motion P) (v : Wave P) : motion e *ᵥ v = v ∘ pre e := by
  ext σ
  simp [motion,Matrix.mulVec,dotProduct,ite_mul,pre_apply]

theorem motion_adj (e : Motion P) : (motion e)ᴴ = motion e.symm := by
  ext σ τ
  have h : τ ∘ e = σ ↔ σ ∘ e.symm = τ := by
    constructor
    · intro a; rw [← a]; ext; simp
    · intro a; rw [← a]; ext; simp
  simp [motion,h,apply_ite (star : ℂ → ℂ)]

theorem motion_cov (e : Motion P) : Covariant (motion e) := by
  constructor
  · intro m v
    rw [motion_mul,motion_mul]
    ext σ
    simp only [Function.comp_apply,pre_apply,component,charge_perm]
  · intro b v
    rw [motion_mul,motion_mul]
    exact funext fun σ => jump_covariant b v σ e

theorem Covariant.add {A B : Mat P} (h : Covariant A) (k : Covariant B) :
    Covariant (A+B) := by
  constructor
  · intro m v
    rw [Matrix.add_mulVec,Matrix.add_mulVec,h.1,k.1]
    ext σ; simp [component,ite_add_ite]
  · intro b v
    rw [Matrix.add_mulVec,Matrix.add_mulVec,h.2,k.2]
    ext σ
    simp [jump,move,← sum_add_distrib,ite_add_ite]

theorem Covariant.scale {A : Mat P} (c : ℂ) (h : Covariant A) : Covariant (c • A) := by
  constructor
  · intro m v
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,h.1]
    ext σ; simp [component,mul_ite]
  · intro b v
    rw [Matrix.smul_mulVec,Matrix.smul_mulVec,h.2,jump_scalar]

theorem cov_zero : Covariant (0 : Mat P) := by
  constructor
  · intro m v; ext; simp [component]
  · intro b v; ext; simp [jump,move]

theorem positive (A : Mat P) (ha : Covariant A) (ht : Covariant Aᴴ)
    (hp : PositiveAtZero A) (v : Wave P) : 0 ≤ (pairing v (A *ᵥ v)).re := by
  have h (w : Wave P) :
      (pairing w ((A+Aᴴ) *ᵥ w)).re = 2 * (pairing w (A *ᵥ w)).re := by
    rw [Matrix.add_mulVec]
    change prodR w (_ + _) = 2 * prodR w _
    rw [add_right,prodR_comm w (Aᴴ *ᵥ w),prodR,prodR,← pairing_adjoint]
    ring
  have e : (A+Aᴴ).IsHermitian := Matrix.IsHermitian.ext fun i j => by simp [add_comm]
  have hh : PositiveAtZero (A+Aᴴ) := fun w hw => by
    rw [h]
    exact mul_nonneg (by norm_num) (hp w hw)
  have r := sector_positive e (ha.add ht) hh v
  rw [h] at r
  linarith

def realize : Plan P → Mat P
  | [] => 0
  | (a,e)::l => (a:ℂ) • motion e + realize l

theorem realize_cov (L : Plan P) : Covariant (realize L) ∧ Covariant (realize L)ᴴ := by
  induction L with
  | nil => simp [realize,cov_zero]
  | cons p l ih =>
    rcases p with ⟨a,e⟩
    rw [realize,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,motion_adj]
    exact ⟨((motion_cov e).scale _).add ih.1,((motion_cov e.symm).scale _).add ih.2⟩

theorem plan_positive {L : Plan P} (hp : PositiveAtZero (realize L)) (v : Wave P) :
    0 ≤ (pairing v (realize L *ᵥ v)).re :=
  positive _ (realize_cov L).1 (realize_cov L).2 hp v

end Bilayer.Block
