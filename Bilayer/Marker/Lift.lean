module

public import Bilayer.Cluster.Norm

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

/-! # Adding a vacant site to the hard-core algebra -/

def pad (k : Key R) : Key (Option R)
  | none => 0
  | some i => k i

def lift : Poly R →ₗ[ℂ] Poly (Option R) where
  toFun x := ⟨fun k => if k none = 0 then x (k ∘ some) else 0⟩
  map_add' _ _ := by ext k; by_cases h : k none = 0 <;> simp [h]
  map_smul' _ _ := by ext k; by_cases h : k none = 0 <;> simp [h]

theorem lift_apply (x : Poly R) (k : Key (Option R)) :
    lift x k = if k none = 0 then x (k ∘ some) else 0 := rfl

omit [Fintype R] [DecidableEq R] in
theorem pad_eq (k : Key (Option R)) (h : k none = 0) : pad (k ∘ some) = k := by
  funext a
  cases a <;> simp [pad,h]

@[simp] theorem lift_ket (k : Key R) : lift (ket k) = ket (pad k) := by
  ext v
  rw [lift_apply,ket_apply,ket_apply]
  by_cases h : v none = 0
  · have he : v ∘ some = k ↔ v = pad k :=
      ⟨fun e => by rw [← e,pad_eq v h], fun e => by subst v; rfl⟩
    simp [h,he]
  have ne : v ≠ pad k := fun e => h (by rw [e]; rfl)
  simp [h,ne]

@[simp] theorem lift_one : lift (1 : Poly R) = 1 := by
  have h : pad (0 : Key R) = 0 := by funext a; cases a <;> rfl
  rw [← ket_zero, lift_ket, h, ket_zero]

theorem occ_pad (k : Key R) : occ (pad k) = (occ k).image some := by
  ext a
  cases a <;> simp [pad]

theorem lift_ket_mul (k l : Key R) :
    lift (ket k * ket l) = lift (ket k) * lift (ket l) := by
  have h : pad (k ⊔ l) = pad k ⊔ pad l := by funext a; cases a <;> rfl
  have hd : Disjoint ((occ k).image some) ((occ l).image some) ↔ Disjoint (occ k) (occ l) := by
    simp [Finset.disjoint_left]
    grind
  rw [lift_ket,lift_ket,ket_mul,ket_mul,occ_pad,occ_pad]
  simp only [hd]
  split <;> simp [h]

@[simp] theorem lift_mul (x y : Poly R) : lift (x*y) = lift x * lift y := by
  conv_lhs => rw [← expand x,← expand y]
  conv_rhs => rw [← expand x,← expand y]
  simp only [sum_mul,mul_sum,map_sum,smul_mul_assoc,mul_smul_comm,map_smul,lift_ket_mul]

end Bilayer.Triplet.Cluster.Marker
