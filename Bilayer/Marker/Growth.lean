module

public import Bilayer.Marker.Shift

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

/-! # The part of the free-edge column left after the two transfers

F is the trace of Z + X Y with the weight removed. The constant
subtracted from it is only the explicit nearest-neighbour coefficient.
Other scalar terms of the same degree are retained.
-/

def growth (z u : ℝ) (i j : R) (X Y Z F : Poly R) : Op R where
  toFun T := X * shift i j T + shift i j X * T + shift i j (Y*T) -
    (cord z i j-X-Y-Z+X*Y) * Diagram.trace z i j (Y*T) +
      (F - (2*(credit u:ℂ)) • (1:Poly R) - Y*F)*T
  map_add' x y := by simp only [mul_add,map_add]; abel
  map_smul' a x := by
    simp only [RingHom.id_apply,mul_smul_comm,map_smul,smul_add,smul_sub]

theorem growth_eq (z u : ℝ) (i j : R) (X Y Z F T : Poly R) :
    growth z u i j X Y Z F T =
      X * shift i j T + shift i j X * T + shift i j (Y*T) -
        (cord z i j-X-Y-Z+X*Y) * Diagram.trace z i j (Y*T) +
          (F - (2*(credit u:ℂ)) • (1:Poly R) - Y*F)*T := rfl

theorem growth_local (h : i ≠ j) (z u : ℝ) (X Y Z F : Poly R) :
    OnPair i j (growth z u i j X Y Z F) := by
  intro v w hi hj
  have he (A : Poly R) : shift i j (v*A) = v * shift i j A := by
    rw [shift,pull_mul,pull_clear h hi hj]
  rw [growth_eq,growth_eq,mul_left_comm Y v,he,he,cut_other hi hj]
  ring

theorem growth_lift (z u : ℝ) (i j : R) (X Y Z F T : Poly R) :
    lift (growth z u i j X Y Z F T) =
      growth z u (some i) (some j) (lift X) (lift Y) (lift Z) (lift F) (lift T) := by
  simp only [growth_eq,map_add,map_sub,lift_mul,lift_shift,lift_cord,lift_cut,map_smul,lift_one]

set_option maxHeartbeats 850000 in
theorem growth_mark (h : i ≠ j) (z u : ℝ) (X Y Z F : Poly R) :
    ((2:ℂ)*z^2) • marked i ((1/2:ℂ) • growth z u i j X Y Z F) =
      growth z u (some i) (some j) (lift X) (lift Y) (lift Z) (lift F)
        (cord z none (some i)) := by
  have hj : some i ≠ some j := fun e => h (Option.some.inj e)
  rw [marked,cord,metric,smul_sum,smul_sum,map_sum]
  refine sum_congr rfl fun a ha => ?_
  simp only [LinearMap.smul_apply,map_smul,mul_smul_comm,smul_smul]
  have he := growth_local hj z u (lift X) (lift Y) (lift Z) (lift F)
    (tile none a) (tile (some i) a) (clear_tile (by simp) a) (clear_tile (by simp) a)
  rw [growth_lift,lift_tile,he]
  congr 1
  ring

end Bilayer.Triplet.Cluster.Marker
