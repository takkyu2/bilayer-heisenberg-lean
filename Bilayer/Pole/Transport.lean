module

public import Bilayer.Pole.Ground
public import Bilayer.Excitation

@[expose] public section
noncomputable section
open Classical Finset
open scoped ComplexConjugate Matrix ComplexOrder

namespace Bilayer.Pole

open Translation Ward
open XY (Op ev ev_sub quadratic_kernel ev_real_le_posSemidef filterOp)

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 300000

def signMatrix (n : ℕ) (g : ℝ) : Op (Vertex n) :=
  Matrix.diagonal fun σ => (parity (P:=box n g) σ : ℂ)

@[simp] theorem sign_adj (n : ℕ) (g : ℝ) : (signMatrix n g)ᴴ = signMatrix n g := by
  ext i j
  by_cases h : i = j
  · subst j; simp [signMatrix]
  simp [signMatrix,h,Ne.symm h]

@[simp] theorem sign_mul (n : ℕ) (g : ℝ) : signMatrix n g * signMatrix n g = 1 := by
  rw [signMatrix,Matrix.diagonal_mul_diagonal]
  have he (σ : XY.Config (Vertex n)) : (parity (P:=box n g) σ : ℂ) *
      (parity (P:=box n g) σ : ℂ) = 1 := by
    rw [← sq,← Complex.ofReal_pow,parity_sq (P:=box n g) σ,Complex.ofReal_one]
  simp only [he,Matrix.diagonal_one]

@[simp] theorem sign_inv (n : ℕ) (g : ℝ) : (signMatrix n g)⁻¹ = signMatrix n g :=
  Matrix.inv_eq_right_inv (sign_mul _ _)

theorem sign_apply (v : Wave (box n g)) : signMatrix n g *ᵥ v = changeBasis g v := by
  funext σ
  erw [signMatrix,Matrix.mulVec_diagonal]
  rfl

theorem sandwich {X : Type} [Fintype X] (v : XY.Wave X) (A B : Op X) :
    ev v (Bᴴ * A * B) = ev (B *ᵥ v) A := by
  change star v ⬝ᵥ ((Bᴴ * A * B) *ᵥ v) = star (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v))
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.star_mulVec,
    Matrix.dotProduct_mulVec]

theorem transported (v : Wave (box n g)) (A : Op (Vertex n)) :
    ev v (signMatrix n g * A * signMatrix n g) = ev (changeBasis g v) A := by
  rw [← sign_apply]
  have h := sandwich (X:=Vertex n) v A (signMatrix n g)
  rw [sign_adj] at h
  convert! h using 1

theorem ev_pairing {P : Period} (v : Wave P) (A : Matrix (Config P) (Config P) ℂ) :
    ev (X:=Site P) v A = pairing (P:=P) v (A *ᵥ v) := by
  unfold XY.ev pairing Matrix.mulVec dotProduct
  congr!

theorem operator_ext {X : Type} [Fintype X] {A B : Op X}
    (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : ∀ v : XY.Wave X, (ev v A).re = (ev v B).re) : A = B := by
  have he (v : XY.Wave X) : (ev v (A-B)).re = 0 := by rw [ev_sub,Complex.sub_re,h,sub_self]
  have hp := ev_real_le_posSemidef (ha.sub hb) (fun v => (he v).ge)
  apply Matrix.ext_of_mulVec_single
  intro i
  have hv := (quadratic_kernel hp).mp (he (Pi.single i 1))
  rwa [Matrix.sub_mulVec,sub_eq_zero] at hv

theorem ev_excitation {P : Period} (u v : Wave P) :
    (ev (X:=Site P) v (excitation P u)).re = (energy P v-energy P u*mass v)/2 := by
  rw [ev_pairing v (excitation P u)]
  have h := excitation_residue P u v
  rw [residue_self] at h
  rw [← h]
  unfold pairing Matrix.mulVec dotProduct
  congr!
  dsimp only
  refine @Fintype.sum_equiv _ _ ℂ ?_ ?_ _ (Equiv.refl _) _ _ ?_
  intro i
  rfl

theorem shifted_energy (u : Wave (box n g)) (hu : mass u = 1) (v : Wave (box n g)) :
    (ev (X:=Vertex n) v (signMatrix n g * shifted u * signMatrix n g)).re =
      (ev (X:=Vertex n) v (excitation (box n g) u)).re := by
  refine Eq.trans ?_ (ev_excitation u v).symm
  erw [transported v,shifted_eval,energy_eq v,energy_eq u,norm_eq v,hu]
  ring

theorem identify (u : Wave (box n g)) (hu : mass u = 1) :
    signMatrix n g * shifted u * signMatrix n g = excitation (box n g) u := by
  refine operator_ext (X:=Vertex n) ?_ (excitation_hermitian _ _) (shifted_energy u hu)
  simp only [Matrix.IsHermitian,Matrix.conjTranspose_mul,sign_adj,
    (shifted_hermitian u).eq,mul_assoc]

theorem conjugate_product (g : ℝ) (A B : Op (Vertex n)) :
    signMatrix n g * (A*B) * signMatrix n g =
      (signMatrix n g * A * signMatrix n g) * (signMatrix n g * B * signMatrix n g) := by
  simp only [← mul_assoc]
  rw [mul_assoc (signMatrix n g * A) (signMatrix n g),sign_mul,mul_one]

theorem conjugate_power (g : ℝ) (A : Op (Vertex n)) (k : ℕ) :
    signMatrix n g * (A^k) * signMatrix n g = (signMatrix n g * A * signMatrix n g)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,conjugate_product,ih,pow_succ]

theorem conjugate_filter (g : ℝ) (A : Op (Vertex n)) (t : ℝ) :
    signMatrix n g * filterOp A t * signMatrix n g =
      filterOp (signMatrix n g * A * signMatrix n g) t := by
  rw [filterOp,filterOp,conjugate_product]
  congr 1
  have he : signMatrix n g * (A^2 + ((t:ℂ)^2) • 1) * signMatrix n g =
      (signMatrix n g * A * signMatrix n g)^2 + ((t:ℂ)^2) • 1 := by
    rw [Matrix.mul_add,Matrix.add_mul,conjugate_power,Matrix.mul_smul,Matrix.smul_mul,
      mul_one,sign_mul]
  rw [← he,Matrix.mul_inv_rev,Matrix.mul_inv_rev,sign_inv,mul_assoc]

end Bilayer.Pole
