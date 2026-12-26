module

public import Bilayer.Triplet.Bell

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Bell transform on the entire spin space -/

abbrev Bits (R : Type) := R × Bool → Bool
abbrev Amplitudes (R : Type) := Bits R → ℂ

def column (k : Key R) (σ : Bits R) : ℂ :=
  ∏ i, (bell (k i) (σ (i,false)) (σ (i,true)) : ℂ)

def encode : Amplitudes R →ₗ[ℂ] Poly R where
  toFun ψ := ⟨fun k => ∑ σ, column k σ * ψ σ⟩
  map_add' ψ φ := by ext k; simp [mul_add,sum_add_distrib]
  map_smul' c ψ := by ext k; simp [mul_sum,mul_left_comm]

def decode : Poly R →ₗ[ℂ] Amplitudes R where
  toFun x σ := ∑ k, x k * column k σ
  map_add' x y := by ext σ; simp [add_mul,sum_add_distrib]
  map_smul' c x := by ext σ; simp [mul_sum,mul_assoc]

theorem encode_apply (ψ : Amplitudes R) (k : Key R) : encode ψ k = ∑ σ, column k σ * ψ σ := rfl

theorem decode_apply (x : Poly R) (σ : Bits R) :
    decode x σ = ∑ k, x k * column k σ := rfl

@[simp] theorem decode_ket (k : Key R) : decode (ket k) = column k := by
  funext σ
  simp [decode_apply,ite_mul]

@[simp] theorem decode_one : decode (1 : Poly R) = column 0 := decode_ket _

def splitBits : Bits R ≃ (R → Bool × Bool) where
  toFun σ i := (σ (i,false), σ (i,true))
  invFun f i := if i.2 then (f i.1).2 else (f i.1).1
  left_inv σ := by funext i; rcases i with ⟨i,b⟩; cases b <;> rfl
  right_inv f := by funext i; rfl

omit [DecidableEq R] in
theorem column_real (k : Key R) (σ : Bits R) : conj (column k σ) = column k σ := by
  simp [column]

theorem column_dual (σ τ : Bits R) :
    ∑ k, column k σ * column k τ = if σ = τ then (2:ℂ)^Fintype.card R else 0 := by
  let f (i : R) (a : Color) := (bell a (σ (i,false)) (σ (i,true)) : ℂ) *
    (bell a (τ (i,false)) (τ (i,true)) : ℂ)
  have he (i : R) : ∑ a, f i a = if splitBits σ i = splitBits τ i then 2 else 0 := by
    simp only [f, splitBits, Equiv.coe_fn_mk, Prod.mk.injEq]
    exact_mod_cast bell_dual (σ (i,false)) (σ (i,true)) (τ (i,false)) (τ (i,true))
  have hh : (∀ i, splitBits σ i = splitBits τ i) ↔ σ = τ :=
    ⟨fun h => splitBits.injective (funext h),fun h => by rw [h]; simp⟩
  simp only [column, ← prod_mul_distrib]
  change ∑ k : Key R, ∏ i, f i (k i) = _
  rw [← Fintype.prod_sum f]
  simp only [he, Fintype.prod_ite_zero, hh,prod_const,card_univ]

theorem column_orth (k l : Key R) :
    ∑ σ, column k σ * column l σ = if k = l then (2:ℂ)^Fintype.card R else 0 := by
  let f (i : R) (b : Bool × Bool) :=
    (bell (k i) b.1 b.2 : ℂ) * (bell (l i) b.1 b.2 : ℂ)
  have he (i : R) : ∑ b, f i b = if k i = l i then 2 else 0 := by
    rw [Fintype.sum_prod_type]
    unfold f
    exact_mod_cast bell_orth (k i) (l i)
  have hh : (∀ i, k i = l i) ↔ k = l := funext_iff.symm
  simp only [column, ← prod_mul_distrib]
  change ∑ σ, ∏ i, f i (splitBits σ i) = _
  rw [Equiv.sum_comp splitBits (fun b => ∏ i, f i (b i)), ← Fintype.prod_sum f]
  simp only [he,Fintype.prod_ite_zero,hh,prod_const,card_univ]

theorem decode_encode (u : Amplitudes R) :
    decode (encode u) = ((2 : ℂ)^Fintype.card R) • u := by
  funext σ
  simp only [decode_apply,encode_apply,sum_mul,Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  simp_rw [mul_right_comm (column _ _) (u _), ← sum_mul, column_dual]
  simp [ite_mul]

theorem encode_decode (x : Poly R) :
    encode (decode x) = ((2 : ℂ)^Fintype.card R) • x := by
  ext k
  simp only [encode_apply,decode_apply,mul_sum,smul_apply]
  rw [sum_comm]
  simp_rw [mul_left_comm (column _ _) (x _), ← mul_sum, column_orth]
  simp [mul_ite,mul_comm]

theorem encode_injective : Function.Injective (encode (R := R)) := by
  intro x y h
  have h' := congrArg decode h
  rw [decode_encode, decode_encode] at h'
  exact smul_right_injective _ (pow_ne_zero _ (by norm_num) :
    (2:ℂ)^Fintype.card R ≠ 0) h'

theorem decode_injective : Function.Injective (decode (R := R)) := by
  intro x y h
  have h' := congrArg encode h
  rw [encode_decode, encode_decode] at h'
  exact smul_right_injective _ (pow_ne_zero _ (by norm_num) :
    (2:ℂ)^Fintype.card R ≠ 0) h'

end Bilayer.Triplet
