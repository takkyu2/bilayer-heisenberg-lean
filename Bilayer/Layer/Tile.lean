module

public import Bilayer.Layer.Angle

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

def tile (n : ℕ) (c : Bool) (i : ℕ) : Coord n :=
  ((if c then 2*n+1-i else i : ℕ) : Coord n)

theorem val_tile (c : Bool) {i : ℕ} (hi : i < n+1) :
    (tile n c i).val = if c then 2*n+1-i else i := by
  rw [tile,ZMod.val_natCast,Nat.mod_eq_of_lt]
  unfold side
  split <;> omega

theorem angle_tile (c : Bool) {i : ℕ} (hi : i < n+1) :
    angle (tile n c i) = point (n+1) c i := by
  have ht : distance (tile n c i) = XY.Square.Bands.node c i := by
    rw [distance,val_tile c hi,side,XY.Square.Bands.node]
    cases c <;> simp <;> omega
  rw [angle,ht,point]

def tiles (n : ℕ) : Bool × Fin (n+1) ≃ Coord n :=
  Equiv.ofBijective (fun z => tile n z.1 z.2) (by
    constructor
    · rintro ⟨c,i⟩ ⟨d,j⟩ he
      have hv := congrArg ZMod.val he
      change (tile n c i).val = (tile n d j).val at hv
      rw [val_tile c i.isLt,val_tile d j.isLt] at hv
      cases c <;> cases d <;> simp at hv ⊢ <;> omega
    · intro x
      have hx := x.val_lt
      unfold side at hx
      by_cases he : x.val < n+1
      · refine ⟨(false,⟨x.val,he⟩),?_⟩
        exact ZMod.natCast_zmod_val x
      refine ⟨(true,⟨2*n+1-x.val,by omega⟩),?_⟩
      apply ZMod.val_injective
      change (tile n true (2*n+1-x.val)).val = x.val
      rw [val_tile true (by omega),ite_eq_left rfl]
      exact Nat.sub_sub_self (show x.val ≤ 2*n+1 by
        apply Nat.le_of_lt_succ
        simpa [side,Nat.mul_add,Nat.add_assoc] using x.val_lt))

def populate (f : Rung n → ℝ) : Grid :=
  fun a b i j => f (tile n a i,tile n b j)

theorem populate_area (f : Rung n → ℝ) :
    area (n+1) (populate f) = ∑ q, f q := by
  symm
  rw [Fintype.sum_prod_type,← Equiv.sum_comp (tiles n)]
  simp only [Fintype.sum_prod_type,area,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro c _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← Equiv.sum_comp (tiles n)]
  simp only [Fintype.sum_prod_type]
  rfl

theorem angle_zero (x : Coord n) : angle x = 0 ↔ x = 0 := by
  have hx := x.val_lt
  rw [angle,div_eq_zero_iff,or_iff_left (by positivity : ((n+1:ℕ):ℝ) ≠ 0),Nat.cast_eq_zero,
    distance,← ZMod.val_eq_zero]
  omega

theorem angle_origin (q : Rung n) :
    angle q.1 = 0 ∧ angle q.2 = 0 ↔ q = 0 := by
  rw [angle_zero,angle_zero]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => by simp [h]⟩

end Bilayer.Layer
