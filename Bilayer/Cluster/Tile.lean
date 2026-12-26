module

public import Bilayer.Cluster.Parity

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

variable {R : Type} [Fintype R] [DecidableEq R]

/-! # A single exposed colour index -/

def colors : Finset Color := univ.erase 0

@[simp] theorem mem_colors {a : Color} : a ∈ colors ↔ a ≠ 0 := by simp [colors]
@[simp] theorem card_colors : colors.card = 3 := by decide +kernel

def point (i : R) (a : Color) : Key R := fun r => if r = i then a else 0
def tile (i : R) (a : Color) : Poly R := ket (point i a)

def slice (i : R) (a : Color) : Op R where
  toFun x := ⟨fun k => if k i = 0 then x (update k i a) else 0⟩
  map_add' x y := by ext k; by_cases h : k i = 0 <;> simp [h]
  map_smul' c x := by ext k; by_cases h : k i = 0 <;> simp [h]

variable {a b : Color} {i j : R} {x y : Poly R} {M : Finset R}

omit [Fintype R] in
theorem slice_apply (x : Poly R) (k : Key R) :
    slice i a x k = if k i = 0 then x (update k i a) else 0 := rfl

theorem occ_point (i : R) (ha : a ≠ 0) : occ (point i a) = {i} := by
  ext l
  by_cases hl : l = i <;> simp [point,hl,ha]

theorem lies_tile (i : R) (ha : a ≠ 0) : Lies {i} (tile i a) := by
  rw [← occ_point i ha]; exact lies_ket _

theorem lies_slice (hx : Lies M x) (i : R) (a : Color) : Lies (M.erase i) (slice i a x) := by
  intro k hk
  rw [slice_apply] at hk
  split at hk
  next h =>
    rw [← hx _ hk]
    ext l
    by_cases e : l = i <;> simp [e,h]
  contradiction

theorem clear_slice (i : R) (a : Color) (x : Poly R) : Clear i (slice i a x) := by
  unfold Clear
  ext k
  by_cases h : k i = 0 <;> simp [hit_apply,slice_apply,h]

theorem tile_ket (i : R) (ha : a ≠ 0) (k : Key R) :
    tile i a * ket k = if k i = 0 then ket (update k i a) else 0 := by
  simp only [tile,ket_mul,occ_point i ha,disjoint_singleton_left,mem_occ,not_not]
  split
  next hk =>
    congr 1
    funext l
    by_cases hl : l = i <;> simp [hl,hk,point]
  rfl

theorem form_tile_adjoint (i : R) (ha : a ≠ 0) (x y : Poly R) :
    form (tile i a * x) y = form x (slice i a y) := by
  induction x using induction_on with
  | sum f ih => simp only [mul_sum,form_sum_left,ih]
  | scale c v ih => rw [mul_smul_comm,form_smul_left,form_smul_left,ih]
  | basis k =>
    rw [tile_ket i ha,form_erase,slice_apply]
    split
    · rw [form_erase]
    simp [form]

theorem slice_ket (i : R) (a : Color) (k : Key R) :
    slice i a (ket k) = if k i = a then ket (update k i 0) else 0 := by
  ext l
  have he : l i = 0 ∧ update l i a = k ↔ k i = a ∧ l = update k i 0 := by
    constructor
    · rintro ⟨hl,rfl⟩
      simp [← hl]
    · rintro ⟨hk,rfl⟩
      simp [← hk]
  rw [slice_apply,ket_apply]
  split_ifs <;> simp_all

theorem slice_tile (i : R) (a : Color) (hb : b ≠ 0) (hx : Clear i x) :
    slice i a (tile i b * x) = if b = a then x else 0 := by
  conv_lhs => rw [← expand x,mul_sum,map_sum]
  conv_rhs => rw [← expand x]
  rw [ite_sum_zero]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : x k = 0
  · simp [h]
  have hk := hx.coeff h
  rw [mul_smul_comm,map_smul,tile_ket i hb,ite_eq_left hk,slice_ket]
  simp [← hk,smul_ite]

theorem form_tile (i : R) (ha : a ≠ 0) (hb : b ≠ 0) (x : Poly R) (hy : Clear i y) :
    form (tile i a * x) (tile i b * y) = if b = a then form x y else 0 := by
  rw [form_tile_adjoint i ha, slice_tile i a hb hy]
  split <;> simp [form]

theorem amp_tile (ha : a ≠ 0) (hx : Clear i x) : amp (tile i a * x) = amp x := by
  have h := form_tile i ha ha x hx
  rw [ite_eq_left rfl,form_self,form_self,← Complex.ofReal_pow,← Complex.ofReal_pow,
    Complex.ofReal_inj] at h
  exact (sq_eq_sq₀ (amp_nonneg _) (amp_nonneg _)).mp h

theorem hit_tiles (i : R) (x : Poly R) :
    hit i x = ∑ a ∈ colors, tile i a * slice i a x := by
  induction x using induction_on with
  | sum f ih => simp only [map_sum,ih,mul_sum]; rw [sum_comm]
  | scale c v ih => simp only [map_smul,ih,mul_smul_comm,smul_sum]
  | basis k =>
    rw [hit_ket]
    by_cases hi : k i = 0
    · simp only [mem_occ,hi,ne_eq,not_true_eq_false,↓reduceIte,slice_ket]
      symm; refine sum_eq_zero fun a ha => ?_; simp [Ne.symm (mem_colors.mp ha)]
    rw [sum_eq_single (k i)]
    · simp [hi,slice_ket,tile_ket i hi]
    · intro a _ ha; simp [slice_ket,Ne.symm ha]
    · simp [hi]

end Bilayer.Triplet.Cluster
