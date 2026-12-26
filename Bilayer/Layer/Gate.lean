module

public import Bilayer.Layer.Sheet

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY (Op adOp hop hop_adj exchange_action number_action)
open scoped Matrix.Norms.L2Operator

def gate (i j : Vertex n) : Op (Vertex n) := 1 + (joint i j + joint i j)

theorem joint_on {i j : Vertex n} (h : i ≠ j) (v : XY.Wave (Vertex n)) (σ : XY.Config (Vertex n)) :
    (joint i j *ᵥ v) σ =
      (if σ i = σ j then 0 else -(v σ + v (σ ∘ Equiv.swap i j))/2) := by
  have he : ((hop i j + hop j i) *ᵥ v) σ =
      if σ i = σ j then 0 else v (σ ∘ Equiv.swap i j) := by
    rw [← hop_adj i j,exchange_action h]
  rw [Matrix.add_mulVec,Pi.add_apply] at he
  simp only [joint,XY.Square.Instrument.piece,Matrix.sub_mulVec,
    Matrix.add_mulVec,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul,he,number_action]
  cases σ i <;> cases σ j <;> norm_num <;> ring

theorem gate_at {i j : Vertex n} (h : i ≠ j) (v : XY.Wave (Vertex n)) (σ : XY.Config (Vertex n)) :
    ‖(gate i j *ᵥ v) σ‖ = ‖v (σ ∘ Equiv.swap i j)‖ := by
  rw [gate,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.add_mulVec,Pi.add_apply,
    Pi.add_apply,joint_on h]
  split
  · rename_i hh
    have he : σ ∘ Equiv.swap i j = σ := by
      funext k
      by_cases hi : k=i
      · simp [hi,hh]
      by_cases hj : k=j
      · simp [hj,hh]
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    rw [he,add_zero,add_zero]
  rw [show ∀ x y : ℂ, x + (-(x+y)/2 + -(x+y)/2) = -y from by intros; ring,norm_neg]

theorem gate_le {i j : Vertex n} (h : i ≠ j) : ‖gate i j‖ ≤ 1 := by
  apply XY.Square.Pulse.norm_by_mass zero_le_one
  intro v
  let e : Equiv.Perm (XY.Config (Vertex n)) :=
    Equiv.arrowCongr (Equiv.swap i j) (Equiv.refl _)
  simp only [one_pow,one_mul,XY.mass,gate_at h]
  exact le_of_eq (Fintype.sum_equiv e _ _ (fun σ => rfl))

theorem step_bound (A : Op (Vertex n)) (e : Bond n) :
    ‖adOp (Pole.term e) A‖ ≤ ‖A‖ := by
  have h := gate_le (i:=firstSite e) (j:=lastSite e) (by simp [firstSite,lastSite])
  have h₁ := (norm_mul_le (gate (firstSite e) (lastSite e)) A).trans
    (mul_le_of_le_one_left (norm_nonneg A) h)
  have h₂ := (norm_mul_le A (gate (firstSite e) (lastSite e))).trans
    (mul_le_of_le_one_right (norm_nonneg A) h)
  have h₃ := (norm_sub_le ..).trans (add_le_add h₁ h₂)
  have he : gate (firstSite e) (lastSite e)*A - A*gate (firstSite e) (lastSite e) =
      (2:ℂ) • adOp (Pole.term e) A := by
    rw [gate,adOp,Pole.term,two_smul,add_mul,mul_add,one_mul,mul_one,add_mul,mul_add]
    abel
  rw [he,norm_smul] at h₃
  norm_num at h₃
  linarith

end Bilayer.Layer
