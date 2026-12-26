module

public import Bilayer.Pole.Polar

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole

open RP XY.Square.Mirror XY.Square.Dots
open XY (Op ladder ladder_commute adOp)
variable {n : ℕ} {g : ℝ} {M : Wall n} {a : Vertex n → ℝ}
variable {A B : Op (Vertex n)} {S : Vertex n → Prop} {i j : Vertex n}
set_option maxHeartbeats 500000

/- The bond at a rung expands the support in the layer direction only.
An in-plane bond increases the distance in each coordinate by at most one. -/

def touches (S : Vertex n → Prop) (e : Bond n) := S (firstSite e) ∨ S (lastSite e)

def grow (S : Vertex n → Prop) (i : Vertex n) :=
  S i ∨ ∃ e, touches S e ∧ (i = firstSite e ∨ i = lastSite e)

def reach (a : Vertex n → ℝ) : ℕ → Vertex n → Prop
  | 0 => fun i => a i ≠ 0
  | k+1 => grow (reach a k)

def Inside (M : Wall n) (S : Vertex n → Prop) :=
  ∀ i, S i → bank M i = true

def localized (S : Vertex n → Prop) (A : Op (Vertex n)) :=
  ∀ i, ¬ S i → ∀ b, Commute A (ladder i b)

theorem joint_comm (hi : ∀ b, Commute A (ladder i b)) (hj : ∀ b, Commute A (ladder j b)) :
    Commute A (joint i j) := by
  have hu := (hi true).mul_right (hi false)
  have hv := (hj true).mul_right (hj false)
  exact (((((hi true).mul_right (hj false)).add_right
    ((hj true).mul_right (hi false))).smul_right _).add_right
      ((hu.mul_right hv).smul_right _)).sub_right ((hu.add_right hv).smul_right _)

theorem field_support (h : ∀ i, a i ≠ 0 → S i) : localized S (field a) := by
  intro i hi b
  unfold field
  apply Commute.sum_left
  intro j _
  by_cases hc : a j = 0
  · rw [hc,Complex.ofReal_zero,zero_smul]
    exact Commute.zero_left _
  have hn : j ≠ i := fun e => hi (e ▸ h j hc)
  have hd (d : Bool) : Commute (ladder j d) (ladder i b) := ladder_commute hn d b
  exact (((hd true).mul_left (hd false)).sub_left
    ((hd false).mul_left (hd true))).smul_left _

theorem remote (ha : localized S A) {e : Bond n} (h : ¬ touches S e) :
    adOp (term e) A = 0 :=
  sub_eq_zero.mpr (joint_comm (ha _ (fun hx => h (.inl hx)))
    (ha _ (fun hx => h (.inr hx)))).symm.eq

theorem step_eq (u : Wave (box n g)) (A : Op (Vertex n)) :
    adOp (shifted u) A = ∑ e, (amount g e : ℂ) • adOp (term e) A := by
  simp only [shifted,operator,adOp,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,add_sub_add_right_eq_sub,Finset.sum_mul,Finset.mul_sum,
    smul_sub,sum_sub_distrib]

theorem spread (u : Wave (box n g)) (ha : localized S A) :
    localized (grow S) (adOp (shifted u) A) := by
  intro i hi b
  rw [step_eq]
  apply Commute.sum_left
  intro e _
  by_cases h : touches S e
  · have hx : i ≠ firstSite e := fun q => hi (.inr ⟨e,h,.inl q⟩)
    have hy : i ≠ lastSite e := fun q => hi (.inr ⟨e,h,.inr q⟩)
    have he : Commute (term e) (ladder i b) := (joint_comm (A:=ladder i b)
      (i:=firstSite e) (j:=lastSite e)
      (fun d => ladder_commute hx b d) (fun d => ladder_commute hy b d)).symm
    have hb := ha i (fun q => hi (.inl q)) b
    exact ((he.mul_left hb).sub_left (hb.mul_left he)).smul_left _
  rw [remote ha h,smul_zero]
  exact Commute.zero_left _

theorem link_first (M : Wall n) (e : Bond n) :
    firstSite (flipLink M e) = flipSite M (lastSite e) := rfl

theorem link_last (M : Wall n) (e : Bond n) :
    lastSite (flipLink M e) = flipSite M (firstSite e) :=
  Prod.ext (translate_flip M e.1 e.2) rfl

def opposite (M : Wall n) (S : Vertex n → Prop) (i : Vertex n) := S (flipSite M i)

theorem touch_opposite (M : Wall n) (S : Vertex n → Prop) (e : Bond n) :
    touches (opposite M S) (flipLink M e) ↔ touches S e := by
  rw [touches,link_first,link_last,opposite,opposite,flip_involutive M _,flip_involutive M _]
  exact or_comm

theorem spread_opposite (u : Wave (box n g)) (ha : localized (opposite M S) A) :
    localized (opposite M (grow S)) (adOp (shifted u) A) := by
  intro i hi
  apply spread u ha
  rintro (h|⟨e,he,h⟩)
  · exact hi (.inl h)
  have ht : touches S (flipLink M e) := by
    rw [← touch_opposite M,flipLink_inv M _]
    exact he
  apply hi
  refine .inr ⟨flipLink M e,ht,?_⟩
  rw [link_first,link_last]
  rcases h with rfl|rfl
  · exact .inr rfl
  · exact .inl rfl

end Bilayer.Pole
