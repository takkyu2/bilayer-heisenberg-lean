module

public import Bilayer.Marker.Growth
public import Bilayer.Corner.Basic

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

open Diagram
variable {z u : ℝ} {X Y Z F T : Poly R}

/-! # A formula entirely in terms of marked pairs and the centre -/

def leg (z : ℝ) (i : R) := cord z none (some i)

theorem shift_leg (hz : 0 < z) (i j : R) :
    shift (some i) (some j) (leg z i) = leg z j := by
  rw [leg,shift,pull_cord hz,Equiv.swap_apply_left,Equiv.swap_apply_of_ne_of_ne
    (by simp) (by simp),leg]

theorem link_leg (hz : 0 < z) (h : i ≠ j) (hi : Clear i Y) (hj : Filled j Y) :
    Diagram.trace z (some i) (some j) (lift Y * leg z i) = transfer j Y := by
  have hp : (z:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [mul_comm,leg,cord,Diagram.trace,LinearMap.smul_apply,smul_mul_assoc,map_smul,
    smul_smul,one_div,inv_mul_cancel₀ (by positivity),one_smul,trace_swap,metric_swap,
    Corner.bridge (show some j ≠ some i by simp [h.symm]) (by simp)
      (lift_filled hj) (lift_clear hi) (clear_lift _) (by simp)]
  rfl

def symbol (z u : ℝ) (i j : R) (X Y Z F : Poly R) : Poly (Option R) :=
  lift X * leg z j + lift (shift i j X) * leg z i + lift (shift i j Y) * leg z j -
    lift (cord z i j-X-Y-Z+X*Y) * transfer j Y +
      lift (F - (2*(credit u:ℂ)) • (1:Poly R) - Y*F) * leg z i

theorem symbol_eq (hz : 0 < z) (h : i ≠ j) (hi : Clear i Y) (hj : Filled j Y) :
    ((2:ℂ)*z^2) • marked i ((1/2:ℂ) • growth z u i j X Y Z F) =
      symbol z u i j X Y Z F := by
  rw [growth_mark h,growth_eq,← leg,shift_leg hz,link_leg hz h hi hj,symbol]
  have he : shift (some i) (some j) (lift Y * leg z i) =
      shift (some i) (some j) (lift Y) * leg z j := by
    rw [← shift_leg hz i j]
    exact pull_mul _ _ _
  simp only [he,lift_shift,lift_cord,map_sub,map_add,map_smul,lift_mul,lift_one]

theorem control_growth (hz : 0 < z) (h : i ≠ j) (hi : Clear i Y) (hj : Filled j Y)
    (hTi : Filled i T) (hTj : Clear j T)
    {B : ℝ} (he : Isotropic (symbol z u i j X Y Z F))
    (hm : total (symbol z u i j X Y Z F) ≤ 6*q z * B) :
    total ((1/2:ℂ) • growth z u i j X Y Z F T) ≤ B * total T := by
  have hv : OnPair i j ((1/2:ℂ) • growth z u i j X Y Z F) := by
    intro v w hv hw
    rw [LinearMap.smul_apply,LinearMap.smul_apply,growth_local h _ _ _ _ _ _ v w hv hw,mul_smul_comm]
  apply convert_bound h hv hTi hTj hz <;> rwa [symbol_eq hz h hi hj]

end Bilayer.Triplet.Cluster.Marker
