module

public import Bilayer.Remesh.Mix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

open Real

def speed (z : XY.Cell) := π * (|(z.1:ℝ)| + |(z.2:ℝ)|)

theorem speed_nn (z : XY.Cell) : 0 ≤ speed z := by unfold speed; positivity

theorem harm_change (k : ℤ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hu : u ≤ 1) :
    |harm k x - harm k (u*x)| ≤ (1-u)*(π*|(k:ℝ)|) := by
  refine (abs_cos_sub_cos_le _ _).trans ?_
  rw [show π*x*k-π*(u*x)*k=(1-u)*(π*k)*x by ring,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hu),abs_of_pos pi_pos,abs_of_nonneg hx.1]
  exact mul_le_of_le_one_right (by have := sub_nonneg.mpr hu; positivity) hx.2

theorem basis_change (z : XY.Cell) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hu : u ≤ 1) :
    |basis z x y - basis z (u*x) (u*y)| ≤ (1-u)*speed z := by
  have h (k l : ℤ) :
      |harm k x * harm l y - harm k (u*x) * harm l (u*y)| ≤
        (1-u)*(π*(|(k:ℝ)|+|(l:ℝ)|)) := by
    rw [show harm k x * harm l y - harm k (u*x) * harm l (u*y) =
      (harm k x-harm k (u*x))*harm l y + harm k (u*x)*(harm l y-harm l (u*y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_of_le_one_right (abs_nonneg (harm k x-harm k (u*x))) (harm_bounds l y)
    have h₂ := mul_le_of_le_one_left (abs_nonneg (harm l y-harm l (u*y))) (harm_bounds k (u*x))
    linarith only [h₁,h₂,harm_change k hx hu,harm_change l hy hu]
  have h₁ := abs_le.mp (h z.1 z.2)
  have h₂ := abs_le.mp (h z.2 z.1)
  rw [abs_le]
  unfold basis speed
  constructor <;> linarith only [h₁,h₂]

def slopeAt (k : ℕ) := ∑ z ∈ disc k, speed z * (cost k * cost 0)

theorem slope_nonneg (k : ℕ) : 0 ≤ slopeAt k := by
  apply sum_nonneg
  intro z _
  exact mul_nonneg (speed_nn _) (by unfold cost; positivity)

def totalSlope := ∑ k ∈ ({1,3,5} : Finset ℕ), slopeAt k

theorem expand_change (hM : Eligible M) (k : ℕ) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hu : u ≤ 1) :
    |expand M k x y - expand M k (u*x) (u*y)| ≤ (1-u)*slopeAt k := by
  rw [expand,expand,← sum_sub_distrib,slopeAt,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  rw [← sub_mul,abs_mul,← mul_assoc]
  exact mul_le_mul (basis_change z hx hy hu) (hM z k 0) (abs_nonneg _)
    (mul_nonneg (sub_nonneg.mpr hu) (speed_nn z))

theorem small_of_tight (hM : Eligible M) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hu : u ≤ 1) (hd : 0 < d) (hd' : d ≤ 1/2)
    (ht : (1-u)*totalSlope ≤ d/1000) : Small d M u x y := by
  intro k hk
  rw [drift,abs_div,abs_of_pos hd,div_le_iff₀ hd,abs_mul,abs_of_nonneg (by linarith : 0 ≤ 1-d)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (by linarith : 1-d ≤ 1)).trans
    ((expand_change hM k hx hy hu).trans ?_)
  have hh : slopeAt k ≤ totalSlope := single_le_sum (f:=slopeAt) (fun i _ => slope_nonneg _) hk
  linarith only [ht,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hu)]

end Bilayer.Remesh
