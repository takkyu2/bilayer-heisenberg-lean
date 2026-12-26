module

public import Bilayer.Pole.Ground
public import Bilayer.Order.Laplacian

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole

open RP XY.Square.Mirror XY.Square.Dots
open XY (Op ladder ladder_adj ladder_apply)

variable {X I : Type} [Fintype X] [Fintype I] {n : ℕ} {g : ℝ}
set_option maxHeartbeats 400000

/-- The Pauli operator with the eigenvalues of twice the physical x spin. -/
def zBit (i : X) : Op X :=
  ladder i true * ladder i false - ladder i false * ladder i true

@[simp] theorem zBit_adj (i : X) : (zBit i)ᴴ = zBit i := by
  simp only [zBit,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,ladder_adj,
    Bool.not_false,Bool.not_true]

theorem zBit_apply (i : X) (v : XY.Wave X) (σ : XY.Config X) :
    (zBit i *ᵥ v) σ = (spin (σ i) : ℂ) * v σ := by
  simp only [zBit,Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Pi.sub_apply,
    ladder_apply,Bool.not_true,Bool.not_false,Function.update_self,Function.update_idem]
  cases h : σ i <;> simp [spin] <;> rw [← h,Function.update_eq_self]

theorem zBit_twins (d : Cut X I) (k : I) :
    Twins d (zBit (d.l k)) (-zBit (d.r k)) := by
  have hx := Twins.bits d k false
  have hy := Twins.bits d k true
  simpa only [zBit,Bool.not_true,Bool.not_false,neg_sub] using (hy.mul hx).sub (hx.mul hy)

theorem twins_sum {α : Type} (s : Finset α) {d : Cut X I} {A B : α → Op X}
    (h : ∀ i, Twins d (A i) (B i)) :
    Twins d (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Twins.zero d
  | @insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

def field (a : X → ℝ) : Op X := ∑ i, (a i : ℂ) • zBit i

@[simp] theorem field_adj (a : X → ℝ) : (field a)ᴴ = field a := by
  simp only [field,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,zBit_adj,
    Complex.star_def,Complex.conj_ofReal]

theorem field_apply (a : X → ℝ) (v : XY.Wave X) (σ : XY.Config X) :
    (field a *ᵥ v) σ = ((∑ i, a i * spin (σ i) : ℝ) : ℂ) * v σ := by
  simp only [field,Matrix.sum_mulVec,Finset.sum_apply,Matrix.smul_mulVec,Pi.smul_apply,
    smul_eq_mul,zBit_apply,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_assoc]

theorem field_wave (a : Site (box n g) → ℝ) (u : Wave (box n g)) :
    field (X:=Vertex n) a *ᵥ changeBasis g u = changeBasis g (Order.wave a u) := by
  funext σ
  erw [field_apply (X:=Vertex n) a]
  change _ = (Translation.parity (P:=box n g) σ : ℂ) *
    ((∑ i : Vertex n, a i * spin (σ i) : ℝ) * u σ)
  change _ * ((Translation.parity (P:=box n g) σ : ℂ) * u σ) = _
  ring

def shadow (M : Wall n) (a : Vertex n → ℝ) (i : Vertex n) : ℝ := -a (flipSite M i)

def OnLeft (M : Wall n) (a : Vertex n → ℝ) : Prop :=
  ∀ i, a i ≠ 0 → bank M i = true

theorem paired {M : Wall n} {a : Vertex n → ℝ} (ha : OnLeft M a) :
    Twins (divide M) (field a) (field (shadow M a)) := by
  let e : Equiv.Perm (Vertex n) := (flip_involutive M).toPerm
  rw [field,field,← Equiv.sum_comp e (fun i => (shadow M a i : ℂ) • zBit i)]
  refine twins_sum _ (fun i => ?_)
  change Twins _ _ (((-a (flipSite M (flipSite M i)) : ℝ) : ℂ) • zBit (flipSite M i))
  rw [flip_involutive M i]
  by_cases h : a i = 0
  · simpa [h] using Twins.zero (divide M)
  have ht := (zBit_twins (divide M) ⟨i,ha i h⟩).smul (a i : ℂ)
  rw [Complex.conj_ofReal,smul_neg] at ht
  rw [Complex.ofReal_neg,neg_smul]
  exact ht

end Bilayer.Pole
