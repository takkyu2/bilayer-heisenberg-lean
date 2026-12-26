module

public import Bilayer.Twelve.Weights

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Reference Gram matrices and their packed evaluation

Digits have 40 bits including the sign bias. The proof of positivity
applies to any payload, even one produced by rounding a poor factor. -/

open SquareBand.Gram

variable {r : ℕ}

def stripe (r : ℕ) (H : ℕ → ℕ → ℤ) : ℤ :=
  ((List.range r).map fun i =>
    singleDigit (((List.range r).map fun j => singleDigit (H i j) j).sum) (r*i)).sum

theorem stripe_pack {M : Table r} (H : ℕ → ℕ → ℤ) (h : ∀ i j, M i j = H i j) :
    pack M = stripe r H := by
  simp only [stripe,singleDigit_eq,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    sum_range,sum_mul,pack,serial,pow_add,h]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by ring

def fmt (r : ℕ) : Format := ⟨40,88,r,[⟨r,40,0⟩]⟩

def rawDot (r : ℕ) (X : List ℕ) (i j : ℕ) :=
  let f := fmt r
  dot f.width f.lane f.rank (f.fast 8 (X.getD i 0)) (f.fast 8 (X.getD j 0))

def gram (r : ℕ) (X : List ℕ) : Table r := fun i j => rawDot r X i j

theorem gram_pack (r : ℕ) (X : List ℕ) : pack (gram r X) = stripe r (rawDot r X) :=
  stripe_pack _ (fun _ _ => rfl)

theorem gram_nonneg (h : (fmt r).ready 8) (X : List ℕ) (v : Fin r → ℝ) :
    0 ≤ evalQ (gram r X) v := by
  have hh := (Format.positive h (fun i : Fin r => X.getD i.val 0)).dotProduct_mulVec_nonneg v
  unfold evalQ
  apply le_trans hh
  apply le_of_eq
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,Format.gram,
    Matrix.of_apply,mul_sum,gram,rawDot]
  apply sum_congr rfl
  intro i _
  exact sum_congr rfl fun j _ => by ring

theorem gram_small (h : (fmt r).ready 8) (X : List ℕ) :
    Small (gram r X) (r * (2^40:ℤ)^2) := by
  intro i j
  have hh (x k : ℕ) : |SquareBand.Gram.entry 40 x k| ≤ 2^40 := by
    have ht : digit 40 x k < 2^40 := Nat.mod_lt _ (by positivity)
    unfold SquareBand.Gram.entry
    rw [abs_le]
    norm_num
    omega
  simp only [gram,rawDot,Format.dot_eq h]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ _k ∈ range r, (2^40:ℤ)^2 := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul,pow_two]
      exact mul_le_mul (hh _ _) (hh _ _) (abs_nonneg _) (by positivity)
    _ = _ := by simp

end Bilayer.Block.Twelve
