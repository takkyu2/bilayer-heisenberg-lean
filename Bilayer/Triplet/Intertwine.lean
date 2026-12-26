module

public import Bilayer.Triplet.Basis

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Intertwining individual physical spin bonds -/

abbrev PhysicalOp (R : Type) := Module.End ℂ (Amplitudes R)

def swap (p q : R × Bool) : PhysicalOp R where
  toFun u σ := u (σ ∘ Equiv.swap p q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def rung (i : R) : PhysicalOp R :=
  (2 : ℂ)⁻¹ • (1 + swap (i,false) (i,true))

def plane (i j : R) : PhysicalOp R :=
  (2 : ℂ)⁻¹ • (swap (i,false) (j,true) + swap (i,true) (j,false) - 1)

omit [Fintype R] in
theorem rung_apply (i : R) (u : Amplitudes R) (σ : Bits R) :
    rung i u σ = (2:ℂ)⁻¹ * (u σ + u (σ ∘ Equiv.swap (i,false) (i,true))) := rfl

omit [Fintype R] in
theorem plane_apply (i j : R) (u : Amplitudes R) (σ : Bits R) :
    plane i j u σ = (2:ℂ)⁻¹ * (u (σ ∘ Equiv.swap (i,false) (j,true)) +
      u (σ ∘ Equiv.swap (i,true) (j,false)) - u σ) := rfl

def colAt (k : Key R) (σ : Bits R) (i : R) : ℂ := bell (k i) (σ (i,false)) (σ (i,true))

omit [Fintype R] in
theorem colAt_out (k : Key R) (σ : Bits R) {i j l : R}
    (hi : l ≠ i) (hj : l ≠ j) (b c : Bool) :
    colAt k (σ ∘ Equiv.swap (i,b) (j,c)) l = colAt k σ l := by
  have he (a : Bool) : Equiv.swap (i,b) (j,c) (l,a) = (l,a) :=
    Equiv.swap_apply_of_ne_of_ne (by simp [hi]) (by simp [hj])
  simp only [colAt,Function.comp_apply,he]

theorem column_rung (i : R) (k : Key R) :
    rung i (column k) = if i ∈ occ k then column k else 0 := by
  funext σ
  let τ := σ ∘ Equiv.swap (i,false) (i,true)
  let a := ∏ l ∈ univ.erase i, colAt k σ l
  have he : (∏ l ∈ univ.erase i, colAt k τ l) = a :=
    prod_congr rfl fun l hl => colAt_out k σ (mem_erase.mp hl).1 (mem_erase.mp hl).1 _ _
  have hv : column k σ = colAt k σ i * a := (mul_prod_erase _ _ (mem_univ i)).symm
  have hw : column k τ = colAt k τ i * a := by
    rw [← he]; exact (mul_prod_erase _ _ (mem_univ i)).symm
  have hb := congrArg (fun z : ℤ => (z : ℂ)) (bell_rung (k i) (σ (i,false)) (σ (i,true)))
  push_cast at hb
  rw [rung_apply, hv, hw, ← add_mul, ite_apply, hv, Pi.zero_apply]
  simp only [colAt, τ, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, hb,
    mem_occ]
  by_cases hk : k i = 0 <;> simp [hk]; ring

def pairTail (i j : R) (k : Key R) (σ : Bits R) : ℂ :=
  ∏ l ∈ (univ.erase i).erase j, colAt k σ l

theorem split_column {i j : R} (h : i ≠ j) (k : Key R) (σ : Bits R) :
    column k σ = (colAt k σ i * colAt k σ j) * pairTail i j k σ := by
  rw [pairTail,mul_assoc,mul_prod_erase _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩),
    mul_prod_erase _ _ (mem_univ i)]
  rfl

theorem tail_swap (i j : R) (k : Key R) (σ : Bits R) (b c : Bool) :
    pairTail i j k (σ ∘ Equiv.swap (i,b) (j,c)) = pairTail i j k σ :=
  prod_congr rfl fun _ hl => colAt_out k σ (mem_erase.mp (mem_erase.mp hl).2).1
    (mem_erase.mp hl).1 _ _

theorem tail_write (i j : R) (k : Key R) (σ : Bits R) (a b : Color) :
    pairTail i j (writePair k i j a b) σ = pairTail i j k σ := by
  refine prod_congr rfl fun l hl => ?_
  simp only [colAt,writePair,ite_eq_right (mem_erase.mp (mem_erase.mp hl).2).1,
    ite_eq_right (mem_erase.mp hl).1]

omit [Fintype R] in
theorem edge_at {i j : R} (h : i ≠ j) (k : Key R) (σ : Bits R) :
    let f := fun (a b : Color) => (coupling (k i) (k j) a b : ℂ) *
      (colAt (writePair k i j a b) σ i * colAt (writePair k i j a b) σ j)
    let z := fun τ => colAt k τ i * colAt k τ j
    z (σ ∘ Equiv.swap (i,false) (j,true)) + z (σ ∘ Equiv.swap (i,true) (j,false)) -
      z σ = ∑ a, ∑ b, f a b := by
  have h₁ (b : Bool) : Equiv.swap (i,b) (j,!b) (i,!b) = (i,!b) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [h])
  have h₂ (b : Bool) : Equiv.swap (i,b) (j,!b) (j,b) = (j,b) :=
    Equiv.swap_apply_of_ne_of_ne (by simp [h.symm]) (by simp)
  have r₁ := h₁ false
  have r₂ := h₁ true
  have r₃ := h₂ false
  have r₄ := h₂ true
  simp only [Bool.not_true, Bool.not_false] at r₁ r₂ r₃ r₄
  simp only [colAt,Function.comp_apply,Equiv.swap_apply_left, Equiv.swap_apply_right, r₁,r₂,r₃,r₄,
    writePair, h.symm, ↓reduceIte]
  exact_mod_cast bell_edge (k i) (k j) (σ (i,false)) (σ (i,true)) (σ (j,false)) (σ (j,true))

theorem column_edge {i j : R} (h : i ≠ j) (k : Key R) :
    plane i j (column k) = decode (edgeCol i j k) := by
  funext σ
  rw [plane_apply,edgeCol,map_smul,map_sum,Pi.smul_apply,smul_eq_mul]
  simp only [map_sum,map_smul,decode_ket,Pi.smul_apply,smul_eq_mul, Finset.sum_apply,
    split_column h, tail_swap, tail_write, ← add_mul, ← sub_mul]
  rw [edge_at h k σ]
  simp only [sum_mul, mul_assoc]

theorem carry {V : Op R} {B : PhysicalOp R}
    (h : ∀ k, B (column k) = decode (V (ket k))) (ψ : Amplitudes R) :
    encode (B ψ) = V (encode ψ) := by
  have he (x : Poly R) : B (decode x) = decode (V x) := by
    rw [← expand x,map_sum,map_sum,map_sum,map_sum]
    exact sum_congr rfl fun k _ => by rw [map_smul,map_smul,decode_ket,h,map_smul,map_smul]
  apply decode_injective
  rw [decode_encode, ← he, decode_encode, map_smul]

theorem encode_rung (i : R) (ψ : Amplitudes R) :
    encode (rung i ψ) = hit i (encode ψ) := by
  apply carry
  intro k
  rw [column_rung,hit_ket]
  split <;> simp

theorem encode_plane {i j : R} (h : i ≠ j) (ψ : Amplitudes R) :
    encode (plane i j ψ) = edge i j (encode ψ) := by
  apply carry
  intro k
  rw [column_edge h, edge_ket]

end Bilayer.Triplet
