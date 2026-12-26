module

public import Bilayer.Remesh.Lipschitz

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

def weight (C : Chart) (k : Slot) :=
  (∑ i ∈ range 26, ∑ j ∈ range 26, |(C k i j:ℝ)| * (1+speed (i,j))) / Factor.unitPrice

theorem weight_nn (C : Chart) (k : Slot) : 0 ≤ weight C k := by
  refine div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) unit_pos.le
  exact mul_nonneg (abs_nonneg _) (add_nonneg zero_le_one (speed_nn _))

def bound (C : Chart) := 1 + ∑ k, weight C k

theorem bound_pos (C : Chart) : 0 < bound C :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => weight_nn _ _)

theorem weight_le (C : Chart) (k : Slot) : weight C k ≤ bound C :=
  (single_le_sum (f:=weight C) (fun _ _ => weight_nn _ _) (mem_univ k)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem program_bounded (C : Chart) (k : Slot) (F : XY.Cell → ℝ)
    (hd : 0 ≤ d) (h : ∀ z, |F z| ≤ d*(1+speed z)) :
    |program C k F| ≤ d*bound C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (weight_le C k) hd)
  change |(∑ i ∈ range 26, ∑ j ∈ range 26, (C k i j:ℝ)*F (i,j)) / Factor.unitPrice| ≤ _
  rw [weight,abs_div,abs_of_pos unit_pos,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ unit_pos.le
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul,mul_left_comm d]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem screen_abs (C : Chart) (x y : ℝ) (k : Slot) :
    |screen (program C) x y k| ≤ bound C := by
  rw [← one_mul (bound C)]
  exact program_bounded C k _ zero_le_one fun z =>
    (basis_bound _ _ _).trans (by rw [one_mul]; exact le_add_of_nonneg_right (speed_nn _))

theorem screen_change (C : Chart) (k : Slot) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hu : u ≤ 1) :
    |screen (program C) x y k - screen (program C) (u*x) (u*y) k| ≤ (1-u)*bound C := by
  rw [screen,screen,← map_sub]
  exact program_bounded C k _ (sub_nonneg.mpr hu) fun z =>
    (basis_change z hx hy hu).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) (sub_nonneg.mpr hu))

end Bilayer.Remesh
