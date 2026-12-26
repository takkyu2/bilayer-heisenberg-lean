module

public import Bilayer.Model
public import Mathlib.Analysis.Matrix.Order

@[expose] public section
noncomputable section

/- Adapted for weighted bilayers from HoneycombLean/Reflection/Completion.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Reflection

open scoped MatrixOrder Matrix
open Matrix

variable {m n : Type} [Fintype m] [Fintype n]

theorem trace_blocks (a : Matrix m m ℝ) (b : Matrix m n ℝ) (c : Matrix n m ℝ)
    (d : Matrix n n ℝ) : trace (fromBlocks a b c d) = trace a + trace d := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem positiveDiag {A : Matrix m m ℝ} {B : Matrix n n ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (fromBlocks A 0 0 B).PosSemidef := by
  let x := CFC.sqrt A
  let y := CFC.sqrt B
  have hx : xᴴ = x := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hy : yᴴ = y := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hx' : x * x = A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have hy' : y * y = B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  simpa only [fromBlocks_conjTranspose, hx, hy, fromBlocks_multiply, hx', hy',
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] using
    posSemidef_self_mul_conjTranspose (fromBlocks x (0 : Matrix m n ℝ) 0 y)

def left (X : Matrix m n ℝ) := CFC.sqrt (X * Xᴴ)
def right (X : Matrix m n ℝ) := CFC.sqrt (Xᴴ * X)

theorem left_pos (X : Matrix m n ℝ) : (left X).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem right_pos (X : Matrix m n ℝ) : (right X).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

@[simp] theorem left_sq (X : Matrix m n ℝ) : left X * left X = X * Xᴴ :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg

@[simp] theorem right_sq (X : Matrix m n ℝ) : right X * right X = Xᴴ * X :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg

@[simp] theorem left_adj (X : Matrix m n ℝ) : (left X)ᴴ = left X := (left_pos X).isHermitian

@[simp] theorem right_adj (X : Matrix m n ℝ) : (right X)ᴴ = right X := (right_pos X).isHermitian

theorem completion (X : Matrix m n ℝ) :
    (fromBlocks (left X) X Xᴴ (right X)).PosSemidef := by
  let S := fromBlocks (0 : Matrix m m ℝ) X Xᴴ 0
  let T := fromBlocks (left X) (0 : Matrix m n ℝ) 0 (right X)
  have hs : IsSelfAdjoint S := by
    change Sᴴ = S
    simp only [S, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose]
  have ht : 0 ≤ T := (positiveDiag (left_pos X) (right_pos X)).nonneg
  have he : S * S = T * T := by simp [S, T, fromBlocks_multiply]
  have he' : CFC.abs S = T := by
    change CFC.sqrt (star S * S) = T
    rw [hs, he, CFC.sqrt_mul_self T ht]
  have hr : 0 ≤ T + S := by
    rw [← he', CFC.abs_add_self S hs, two_smul]
    exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)
  simpa [T, S, fromBlocks_add] using nonneg_iff_posSemidef.mp hr

theorem trace_nonneg {A B : Matrix m m ℝ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ trace (A * B) := by
  have h := (ha.conjTranspose_mul_mul_same (CFC.sqrt B)).trace_nonneg
  rw [trace_mul_cycle, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ hb.nonneg, trace_mul_comm] at h
  exact h

def cross (X : Matrix m n ℝ) (A : Matrix m m ℝ) (B : Matrix n n ℝ) : ℝ :=
  trace (A * X * Bᴴ * Xᴴ)

theorem cross_symm (X : Matrix m n ℝ) (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    cross Xᴴ B A = cross X A B := by
  have h := trace_conjTranspose (A * X * Bᴴ * Xᴴ)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, star_trivial] at h
  unfold cross
  rw [conjTranspose_conjTranspose, ← h, trace_mul_comm X]
  simp only [Matrix.mul_assoc]

theorem reflection (X : Matrix m n ℝ) (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    2 * cross X A B ≤ cross (left X) A A + cross (right X) B B := by
  let L := fromBlocks A (0 : Matrix m n ℝ) 0 (-B)
  have h := trace_nonneg ((completion X).mul_mul_conjTranspose_same L) (completion X)
  simp only [L, fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_neg,
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, zero_add, add_zero, trace_blocks, trace_add, trace_neg] at h
  have he := cross_symm X A B
  simp only [cross, left_adj, right_adj, conjTranspose_conjTranspose] at he ⊢
  linarith

theorem reflected_nonneg {X : Matrix m m ℝ} (hx : X.PosSemidef) (A : Matrix m m ℝ) :
    0 ≤ cross X A A := by
  rw [cross, hx.isHermitian.eq]
  exact trace_nonneg (hx.mul_mul_conjTranspose_same A) hx

end Reflection

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Reflection/Strip.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Reflection

open Matrix
open scoped MatrixOrder

variable {m n ι : Type} [Fintype m] [Fintype n] [Fintype ι]

structure Half (ι m : Type) where
  core : Matrix m m ℝ
  port : ι → Matrix m m ℝ

def weight (X : Matrix m n ℝ) : ℝ := trace (X * Xᴴ)

def value (A : Half ι m) (B : Half ι n) (X : Matrix m n ℝ) : ℝ :=
  trace (A.core * (X * Xᴴ)) + trace (B.core * (Xᴴ * X)) -
    ∑ i, cross X (A.port i) (B.port i)

def Lower (A : Half ι m) (B : Half ι n) (e : ℝ) : Prop :=
  ∀ X, e * weight X ≤ value A B X

@[simp] theorem weight_left (X : Matrix m n ℝ) : weight (left X) = weight X := by
  rw [weight, left_adj, left_sq, weight]

@[simp] theorem weight_right (X : Matrix m n ℝ) : weight (right X) = weight X := by
  rw [weight, right_adj, right_sq, trace_mul_comm, weight]

theorem weight_nonneg (X : Matrix m n ℝ) : 0 ≤ weight X :=
  (posSemidef_self_mul_conjTranspose X).trace_nonneg

theorem doubled (A : Half ι m) (B : Half ι n) (X : Matrix m n ℝ) :
    value A A (left X) + value B B (right X) ≤ 2 * value A B X := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => reflection X (A.port i) (B.port i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  simp only [value, left_adj, left_sq, right_adj, right_sq]
  linarith

theorem lower_cut {A : Half ι m} {B : Half ι n} {a b : ℝ}
    (ha : Lower A A a) (hb : Lower B B b) : Lower A B ((a + b) / 2) := by
  intro X
  have hl := ha (left X)
  have hr := hb (right X)
  rw [weight_left] at hl
  rw [weight_right] at hr
  linarith [doubled A B X]

theorem double_strip {A : Half ι m} (h : Lower A A 0)
    (B : Half ι n) (X : Matrix m n ℝ) :
    value B B (right X) ≤ 2 * value A B X := by
  have ha := h (left X)
  rw [zero_mul] at ha
  linarith [doubled A B X]

/-- End energies of bounded size disappear when a strip is repeatedly reflected.
The index counts the doublings, so the physical length grows as 2^k. -/
theorem strip_comparison (E : ℕ → ℝ) (e C : ℝ)
    (hstep : ∀ k, E (k + 1) ≤ 2 * E k)
    (hbulk : ∀ k : ℕ, 2 ^ k * e - C ≤ E k) : e ≤ E 0 := by
  have hu (k : ℕ) : E k ≤ 2 ^ k * E 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      linarith [hstep k]
  have ht := tendsto_const_nhds (x := C) |>.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hb : e - E 0 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with k
    rw [le_div_iff₀ (by positivity)]
    linarith [hbulk k, hu k]
  linarith

end Reflection

end Bilayer

/- Adapted for weighted bilayers from HoneycombLean/Reflection/Cross.lean (Apache-2.0). -/


open Classical Filter Topology
open scoped ComplexConjugate

namespace Bilayer

namespace Reflection

open Matrix Finset

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def jump (a : m → ℝ) (f : m → m) : Matrix m m ℝ :=
  Matrix.of fun i j => if f i = j then a i else 0

omit [Fintype n] [DecidableEq n] in
theorem jump_mul (a : m → ℝ) (f : m → m) (X : Matrix m n ℝ) (i : m) (j : n) :
    (jump a f * X) i j = a i * X (f i) j := by
  simp [jump, Matrix.mul_apply, ite_mul]

omit [Fintype m] [DecidableEq m] in
theorem mul_jump (b : n → ℝ) (g : n → n) (X : Matrix m n ℝ) (i : m) (j : n) :
    (X * (jump b g)ᴴ) i j = X i (g j) * b j := by
  simp [jump, Matrix.mul_apply, mul_ite]

theorem cross_jump (X : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ)
    (f : m → m) (g : n → n) :
    cross X (jump a f) (jump b g) =
      ∑ i, ∑ j, a i * b j * X i j * X (f i) (g j) := by
  unfold cross
  rw [Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [mul_jump, jump_mul, conjTranspose_apply, star_trivial]
  ring

omit [DecidableEq m] [DecidableEq n] in
theorem weight_entries (X : Matrix m n ℝ) :
    weight X = ∑ i, ∑ j, X i j ^ 2 := by
  simp [weight, Matrix.trace, Matrix.mul_apply, sq]

omit [DecidableEq m] [DecidableEq n] in
theorem keep_left (X : Matrix m n ℝ) (i k : m) :
    ∑ j, left X i j * left X k j = ∑ j, X i j * X k j := by
  have h : (left X * (left X)ᴴ) i k = (X * Xᴴ) i k := by rw [left_adj, left_sq]
  simpa only [Matrix.mul_apply, conjTranspose_apply, star_trivial] using h

omit [DecidableEq m] [DecidableEq n] in
theorem keep_right (X : Matrix m n ℝ) (i k : n) :
    ∑ j, right X i j * right X k j = ∑ j, X j i * X j k := by
  have h : (right X * (right X)ᴴ) i k = (Xᴴ * X) i k := by rw [right_adj, right_sq]
  simpa only [Matrix.mul_apply, conjTranspose_apply, star_trivial] using h

theorem cross_shift (X : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) (d : ℝ) :
    cross X (jump (fun i => a i - d) id) (jump b id) =
      cross X (jump a id) (jump b id) - d * ∑ i, ∑ j, b j * X i j ^ 2 := by
  simp only [cross_jump, id_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem cross_both (X : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) (d : ℝ) :
    cross X (jump (fun i => a i - d) id) (jump (fun i => b i - d) id) =
      cross X (jump a id) (jump b id) - d * ∑ i, ∑ j, a i * X i j ^ 2 -
        d * ∑ i, ∑ j, b j * X i j ^ 2 + d ^ 2 * weight X := by
  simp only [cross_jump, id_eq, weight_entries, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem crossing (X : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) (d : ℝ) :
    2 * (cross X (jump a id) (jump b id) +
      d * ((∑ i, ∑ j, a i * X i j ^ 2) - ∑ i, ∑ j, b j * X i j ^ 2) -
      d ^ 2 / 2 * weight X) ≤
      cross (left X) (jump a id) (jump a id) + cross (right X) (jump b id) (jump b id) := by
  have h := reflection X (jump (fun i => a i - d) id) (jump b id)
  have h₁ : (∑ i, ∑ j, a i * left X i j ^ 2) = ∑ i, ∑ j, a i * X i j ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    simp only [← Finset.mul_sum, sq, keep_left]
  have h₂ : (∑ i, ∑ j, a j * left X i j ^ 2) = ∑ i, ∑ j, a i * X i j ^ 2 := by
    rw [sum_comm, ← h₁]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show left X j i = left X i j by simpa using (left_pos X).isHermitian.apply i j]
  rw [cross_shift, cross_both, weight_left, h₁, h₂] at h
  linarith

end Reflection

end Bilayer
