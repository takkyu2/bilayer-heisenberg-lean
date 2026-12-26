module

public import Bilayer.Field.Sign

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Field
open Translation Response Bilayer.Order


variable {n L : ℕ} {g : ℝ} {P : Period} {u : Wave (box n g)} {v : Wave (plane n)}

attribute [-instance] XY.configFintype

open Isolated

theorem twoSigns (x y : Config (plane n)) (r : Rung n) :
    spin (combine x y (r,false)) * spin (combine x y (r,true)) =
      spin (x (index n r)) * spin (y (index n r)) := by
  obtain ⟨i,rfl⟩ : ∃ i, planePos n i = r := ⟨index n r,pos_index r⟩
  have hf := combine_apply x y i false
  have ht := combine_apply x y i true
  rw [twoPlanes_apply,Bool.xor_false, ite_eq_right (by decide)] at hf
  rw [twoPlanes_apply,Bool.xor_true, ite_eq_left rfl] at ht
  rw [index_pos,← hf,← ht]
  cases i.2 <;> simp [mul_comm] <;> rfl

theorem separated (v w : Wave (plane n)) (r : Rung n) :
    ∑ σ, ‖tensor v w σ‖^2 * (spin (σ (r,false)) * spin (σ (r,true))) =
      meanZ v (index n r) * meanZ w (index n r) := by
  rw [← Equiv.sum_comp (splitConfig n).symm (fun σ =>
    ‖tensor v w σ‖^2 * (spin (σ (r,false)) * spin (σ (r,true)))), Fintype.sum_prod_type,
    meanZ, meanZ,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  change ‖tensor v w (combine x y)‖^2 *
    (spin (combine x y (r,false)) * spin (combine x y (r,true))) = _
  rw [twoSigns,tensor_apply,norm_mul,mul_pow]
  ring

theorem rung_down (hv : mass v = 1) (r : Rung n) :
    swapCost (marshall (pair v)) (r,false) (r,true) ≤ (1 - meanZ v (index n r)^2)/2 := by
  apply (same_bound (pair v) r).trans
  simp only [← mul_div_assoc,mul_add,mul_one,← sum_div,sum_add_distrib]
  rw [show ∑ σ, ‖pair v σ‖^2 = 1 from pair_mass hv,pair,separated,reversed]
  exact le_of_eq (by ring)

end Bilayer.Field
