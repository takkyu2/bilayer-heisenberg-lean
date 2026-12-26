module

public import Bilayer.Model

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


/-!
# Finite algebra of hard-core triplet creation operators

A monomial specifies a color on each occupied rung. Occupations at a
common rung kill the product, even when the two colors coincide.
Coordinates and all estimates below are in the full four-state basis.
-/

abbrev Color := Fin 4
abbrev Key (R : Type) := R → Color

@[ext] structure Poly (R : Type) where
  val : Key R → ℂ

variable {R : Type}

instance : CoeFun (Poly R) (fun _ => Key R → ℂ) := ⟨Poly.val⟩

theorem val_injective : Function.Injective (@Poly.val R) :=
  fun _ _ h => Poly.ext h

instance : Zero (Poly R) := ⟨⟨0⟩⟩
instance : Add (Poly R) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (Poly R) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (Poly R) := ⟨fun x y => ⟨x.val - y.val⟩⟩
instance : SMul ℕ (Poly R) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℤ (Poly R) := ⟨fun n x => ⟨n • x.val⟩⟩
instance : SMul ℂ (Poly R) := ⟨fun n x => ⟨n • x.val⟩⟩

instance : AddCommGroup (Poly R) :=
  val_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def coords : Poly R →+ (Key R → ℂ) where
  toFun := Poly.val
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℂ (Poly R) :=
  Function.Injective.module ℂ coords val_injective (fun _ _ => rfl)

def coefficients : Poly R ≃ₗ[ℂ] (Key R → ℂ) where
  toFun := Poly.val
  invFun := Poly.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem zero_apply (k : Key R) : (0 : Poly R) k = 0 := rfl
@[simp] theorem add_apply (x y : Poly R) (k : Key R) : (x + y) k = x k + y k := rfl
@[simp] theorem neg_apply (x : Poly R) (k : Key R) : (-x) k = -x k := rfl
@[simp] theorem sub_apply (x y : Poly R) (k : Key R) : (x - y) k = x k - y k := rfl
@[simp] theorem smul_apply (c : ℂ) (x : Poly R) (k : Key R) : (c • x) k = c * x k := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Poly R) (k : Key R) :
    (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  change coords (∑ i ∈ s, f i) k = _
  rw [map_sum, Finset.sum_apply]
  rfl

variable [Fintype R] [DecidableEq R]

def occ (k : Key R) : Finset R := univ.filter fun i => k i ≠ 0

omit [DecidableEq R] in
@[simp] theorem mem_occ {k : Key R} {i : R} : i ∈ occ k ↔ k i ≠ 0 := by simp [occ]

omit [DecidableEq R] in
@[simp] theorem occ_zero : occ (0 : Key R) = ∅ := by ext; simp

omit [DecidableEq R] in
@[simp] theorem occ_empty (k : Key R) : occ k = ∅ ↔ k = 0 := by
  constructor
  · intro h
    funext i
    by_contra hn
    have : i ∈ occ k := mem_occ.mpr hn
    simp [h] at this
  · rintro rfl; exact occ_zero

omit [Fintype R] [DecidableEq R] in
@[simp] theorem join_zero (k : Key R) : k ⊔ 0 = k := by
  funext i
  exact max_eq_left (Fin.zero_le _)

omit [Fintype R] [DecidableEq R] in
@[simp] theorem zero_join (k : Key R) : 0 ⊔ k = k := by rw [sup_comm, join_zero]

@[simp] theorem occ_join (k l : Key R) : occ (k ⊔ l) = occ k ∪ occ l := by
  ext i
  simp only [mem_occ, mem_union, Pi.sup_apply]
  have h (x y : Color) : x ⊔ y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by revert x y; decide +kernel
  exact h _ _

theorem join_eq_zero {k l : Key R} : k ⊔ l = 0 ↔ k = 0 ∧ l = 0 := by
  rw [← occ_empty, occ_join, union_eq_empty, occ_empty, occ_empty]

def ket (k : Key R) : Poly R := ⟨fun t => if t = k then 1 else 0⟩

omit [DecidableEq R] in
@[simp] theorem ket_apply (k l : Key R) : ket k l = if l = k then 1 else 0 := rfl

instance : One (Poly R) := ⟨ket 0⟩

omit [DecidableEq R] in
@[simp] theorem one_apply (k : Key R) : (1 : Poly R) k = if k = 0 then 1 else 0 := rfl

omit [DecidableEq R] in
@[simp] theorem ket_zero : ket (0 : Key R) = 1 := rfl

theorem expand (x : Poly R) : (∑ k, x k • ket k) = x := by
  ext k
  simp [mul_ite]

theorem induction_on {p : Poly R → Prop} (x : Poly R)
    (basis : ∀ k, p (ket k))
    (sum : ∀ f : Key R → Poly R, (∀ k, p (f k)) → p (∑ k, f k))
    (scale : ∀ (c : ℂ) (y : Poly R), p y → p (c • y)) : p x := by
  rw [← expand x]
  exact sum _ fun k => scale _ _ (basis k)

def times (k l : Key R) : Poly R :=
  if Disjoint (occ k) (occ l) then ket (k ⊔ l) else 0

instance : Mul (Poly R) :=
  ⟨fun x y => ∑ k, ∑ l, (x k * y l) • times k l⟩

theorem mul_expand (x y : Poly R) : x * y = ∑ k, ∑ l, (x k * y l) • times k l := rfl

theorem swap_prod (x y : Poly R) : x * y = y * x := by
  rw [mul_expand, mul_expand y, sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simp only [mul_comm, times, disjoint_comm, sup_comm]

theorem dist_prod (x y z : Poly R) : (x + y) * z = x*z + y*z := by
  simp only [mul_expand, add_apply, add_mul, add_smul, sum_add_distrib]

theorem scale_prod (c : ℂ) (x y : Poly R) : (c • x) * y = c • (x * y) := by
  simp only [mul_expand, smul_apply, smul_sum, smul_smul, mul_assoc]

theorem sum_prod (f : Key R → Poly R) (y : Poly R) :
    (∑ i, f i) * y = ∑ i, f i * y := by
  simp only [mul_expand, sum_apply, Finset.sum_mul, sum_smul]
  conv_lhs => arg 2; ext k; rw [sum_comm]
  rw [sum_comm]

theorem zprod (y : Poly R) : 0 * y = 0 := by simp [mul_expand]

@[simp] theorem ket_mul (k l : Key R) : ket k * ket l =
    if Disjoint (occ k) (occ l) then ket (k ⊔ l) else 0 := by
  rw [mul_expand, sum_eq_single k]
  · rw [sum_eq_single l]
    · simp [times]
    · intro a _ ha
      simp [ha]
    · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem unit_prod (x : Poly R) : (1 : Poly R) * x = x := by
  induction x using induction_on with
  | basis k => change ket 0 * ket k = _; rw [ket_mul]; simp
  | sum f ih => rw [swap_prod, sum_prod]; exact sum_congr rfl fun i _ => (swap_prod _ _).trans (ih i)
  | scale c y ih => rw [swap_prod, scale_prod, swap_prod y, ih]

theorem ket_assoc (k l m : Key R) :
    ket k * ket l * ket m = ket k * (ket l * ket m) := by
  have hz (x : Poly R) : x * 0 = 0 := (swap_prod _ _).trans (zprod _)
  by_cases h : Disjoint (occ k) (occ l) <;>
    by_cases h' : Disjoint (occ k) (occ m) <;>
    by_cases h'' : Disjoint (occ l) (occ m) <;>
    simp [h,h',h'',hz,zprod,sup_assoc]

theorem assoc_prod (x y z : Poly R) : x * y * z = x * (y * z) := by
  have sum_right (f : Key R → Poly R) (u : Poly R) : u * ∑ i, f i = ∑ i, u * f i := by
    rw [swap_prod, sum_prod]
    exact sum_congr rfl fun i _ => swap_prod _ _
  have scale_right (c : ℂ) (u v : Poly R) : u * (c • v) = c • (u*v) := by
    rw [swap_prod, scale_prod, swap_prod]
  induction x using induction_on with
  | sum f ih => simp only [sum_prod, ih]
  | scale c u ih => rw [scale_prod,scale_prod,ih,scale_prod]
  | basis k =>
    induction y using induction_on with
    | sum f ih => simp only [sum_prod, sum_right, ih]
    | scale c u ih => rw [scale_right,scale_prod,ih,scale_prod,scale_right]
    | basis l =>
      induction z using induction_on with
      | sum f ih => simp only [sum_right, ih]
      | scale c u ih => rw [scale_right, ih, scale_right, scale_right]
      | basis m => exact ket_assoc k l m

instance : CommRing (Poly R) where
  mul_comm := swap_prod
  mul_assoc := assoc_prod
  one_mul := unit_prod
  mul_one x := (swap_prod _ _).trans (unit_prod x)
  zero_mul := zprod
  mul_zero x := (swap_prod _ _).trans (zprod x)
  right_distrib := dist_prod
  left_distrib x y z := by rw [swap_prod, dist_prod, swap_prod y, swap_prod z]

instance : Algebra ℂ (Poly R) :=
  Algebra.ofModule scale_prod (by intros; rw [mul_comm, scale_prod, mul_comm])

end Bilayer.Triplet
