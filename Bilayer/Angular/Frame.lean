module

public import Bilayer.Dynamic.Mean
public import Bilayer.Angular.Moment

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators

variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! # Averaging the phase at diagonal displacements -/

def step (b : Bool) : Addr := ((1,1),b)
def cross (k : Rung n) := cosC k.1 * cosC k.2

theorem char_sum (k : Rung n) :
    (∑ f : Frame, charC k (wrap n (turnCell f (1,1)))) = 8 * (cross k:ℂ) := by
  have he : wrap n (1,1) = ex n + ey n := by rw [ex,ey,← map_add]; rfl
  have ht : wrap n (1,-1) = ex n + -ey n := by rw [ex,ey,← map_neg,← map_add]; rfl
  have hl : wrap n (-1,1) = -ex n + ey n := by rw [ex,ey,← map_neg,← map_add]; rfl
  have hd : wrap n (-1,-1) = -ex n + -ey n := by
    rw [ex,ey,← map_neg,← map_neg,← map_add]; rfl
  simp only [Frame,Fintype.sum_prod_type,Fintype.sum_bool,turnCell,Prod.swap_prod_mk,
    ite_true,Bool.false_eq_true,ite_false,he,ht,hl,hd,charC_add,charC_neg,charC_ex,charC_ey]
  apply Complex.ext <;> simp [cross,cosC] <;> ring

theorem basis_sum (p j : Mode n) (b : Bool) :
    (∑ f : Frame, basis p (place j (orient f (step b)))) =
      (8:ℂ)*cross p.1*basis p (place j ((0:Cell),b)) := by
  simp only [basis,place,step,orient,charC_add,← mul_sum,char_sum,map_zero,add_zero]
  ring

theorem kernel_sum (p i j : Mode n) (b : Bool) :
    (∑ f : Frame, kernel p i (place j (orient f (step b)))) =
      8*cross p.1*kernel p i (place j ((0:Cell),b)) := by
  simp only [kernel,ar,ai,sum_add_distrib,← mul_sum,← Complex.re_sum,← Complex.im_sum,basis_sum]
  simp
  ring

theorem offset_tiles (p : Mode n) (k : ℕ) (b : Bool) :
    (∑ f : Frame, Dynamic.offset u k p (orient f (step b))) =
      8*cross p.1*Dynamic.offset u k p ((0:Cell),b) := by
  simp only [Dynamic.offset,← sum_div,← mul_div_assoc,mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum,kernel_sum,mul_left_comm]

end Bilayer.Angular
