module

public import Bilayer.SpinGap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Response
open Translation Ward

variable {P : Period} {g : ℝ} {n : ℕ}

/-!
# A quarter rotation around the density axis

The local matrix has entries (1+i)/2 on the diagonal and (-1+i)/2
off it. We keep the skew operator B real. Conjugating by the rotation
sends B to iX, with X the diagonal Pauli matrix.
-/

def entry (s t : Bool) : ℂ := if s = t then (1+Complex.I)/2 else (-1+Complex.I)/2

theorem entry_orth (s t : Bool) :
    ∑ b : Bool, conj (entry b s) * entry b t = if s = t then 1 else 0 := by
  cases s <;> cases t <;> simp [entry, Complex.conj_I, map_ofNat] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

theorem entry_turn (s t : Bool) :
    entry s (!t) * (spin t : ℂ) = Complex.I * (spin s : ℂ) * entry s t := by
  cases s <;> cases t <;> simp [entry,spin] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

def rot (P : Period) : Operator P :=
  Matrix.of fun σ τ => ∏ i, entry (σ i) (τ i)

theorem rot_orth (P : Period) : (rot P)ᴴ * rot P = 1 := by
  ext σ τ
  let f (i : Site P) (b : Bool) := conj (entry b (σ i)) * entry b (τ i)
  have h : (∀ i, σ i = τ i) ↔ σ = τ :=
    ⟨fun h => funext h,fun e => by rw [e]; simp⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rot, Matrix.of_apply,
    Complex.star_def, map_prod, ← prod_mul_distrib, Matrix.one_apply]
  change ∑ η : Config P, ∏ i, f i (η i) = _
  rw [← Fintype.prod_sum f]
  simp only [f,entry_orth,Fintype.prod_ite_zero,h,prod_const,one_pow]

def turn (v : Wave P) := rot P *ᵥ v

theorem turn_apply (v : Wave P) (σ : Config P) :
    turn v σ = ∑ τ, rot P σ τ * v τ := rfl

theorem turn_pair (v w : Wave P) : pairing (turn v) (turn w) = pairing v w := by
  unfold turn
  rw [pairing_adjoint,Matrix.mulVec_mulVec,rot_orth,Matrix.one_mulVec]

theorem turn_mass (v : Wave P) : mass (turn v) = mass v := by
  have h := turn_pair v v
  rwa [pairing_self,pairing_self,Complex.ofReal_inj] at h

theorem rot_exchange (σ τ : Config P) (r : Cells P) (d : Fin 5) :
    rot P (σ ∘ exchange P r d) τ = rot P σ (τ ∘ exchange P r d) := by
  refine Fintype.prod_equiv (exchange P r d) _ _ fun i => ?_
  simp [exchange]

theorem turn_swap (v : Wave P) : swapAction (turn v) = turn (swapAction v) := by
  funext σ
  change (∑ r, ∑ d, (P.w d : ℂ) * ∑ τ, rot P (σ ∘ exchange P r d) τ * v τ) =
    ∑ τ, rot P σ τ * (∑ r, ∑ d, (P.w d : ℂ) * v (τ ∘ exchange P r d))
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => Fintype.sum_equiv (pre (exchange P r d)) _ _ fun τ => ?_
  rw [pre_apply,exchange_twice,rot_exchange,mul_left_comm]

theorem turn_excitation (u v : Wave P) :
    excitation P u *ᵥ turn v = turn (excitation P u *ᵥ v) := by
  funext σ
  rw [excitation_apply,turn_swap]
  simp only [turn_apply,excitation_apply,← mul_div_assoc,
    ← sum_div,mul_sub,sum_sub_distrib,mul_sum]
  congr 2
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def B (a : Site P → ℝ) (v : Wave P) : Wave P :=
  fun σ => ∑ i, -(a i : ℂ) * (spin (σ i) : ℂ) * v (toggle i σ)

def Z (a : Site P → ℝ) (v : Wave P) : Wave P :=
  fun σ => ∑ i, (a i : ℂ) * v (toggle i σ)

theorem rot_turn (σ τ : Config P) (i : Site P) :
    rot P σ (toggle i τ) * (spin (τ i) : ℂ) =
      Complex.I * (spin (σ i) : ℂ) * rot P σ τ := by
  have h : (∏ j ∈ univ.erase i, entry (σ j) (toggle i τ j)) =
      ∏ j ∈ univ.erase i, entry (σ j) (τ j) := by
    refine prod_congr rfl fun j hj => ?_
    rw [toggle_other _ (mem_erase.mp hj).1]
  simp only [rot, Matrix.of_apply]
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _
    (fun j => entry (σ j) (τ j)) (mem_univ i),h,toggle_at,mul_right_comm,entry_turn,mul_assoc]

theorem turn_B (a : Site P → ℝ) (v : Wave P) :
    turn (B a v) = Complex.I • diagonalSpin (mode a) (turn v) := by
  funext σ
  simp only [turn_apply,B,Pi.smul_apply,smul_eq_mul,diagonalSpin,
    mode, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  symm
  apply Fintype.sum_equiv (toggleEquiv i)
  intro τ
  change _ = rot P σ (toggle i τ) * (-(a i : ℂ) * (spin (toggle i τ i) : ℂ) *
    v (toggle i (toggle i τ)))
  have ht : spin (toggle i τ i) = -spin (τ i) := by
    rw [toggle_at]; cases τ i <;> simp [spin]
  rw [ht,Complex.ofReal_neg,toggle_twice]
  linear_combination -(a i : ℂ) * v τ * rot_turn σ τ i

end Bilayer.Response
