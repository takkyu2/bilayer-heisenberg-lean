module

public import Bilayer.Marker.Contract
public import Bilayer.Spin.Factor
public import Bilayer.Cluster.Symmetric

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}


variable {w v x' y' : Poly R} {a a' b b' c c' z u : ℝ}

def hops (z : ℝ) (i j : R) (x v : Poly R) :=
  x * pairOp z i j v + pairOp z i j x * v

theorem Change.moving (hx : Change x x' a a') (hz : 0 < z) (h : i ≠ j)
    (hx₀ : EndPiece i j x) (hx₁ : EndPiece i j x')
    (hi : Filled i v) (hj : Clear j v) :
    Change (hops z i j x v) (hops z i j x' v)
      (817/1000*a*total v) (817/1000*a'*total v) := by
  have hb := hx₁.sub hx₀
  refine ⟨(joint_hop hz h hx₀.1 hx₀.2.1 hi hj hx₀.2.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (by norm_num)) (total_nonneg _)),?_⟩
  rw [show hops z i j x' v - hops z i j x v = hops z i j (x'-x) v by
    simp only [hops,map_sub,sub_mul]; abel,← sub_mul,← mul_sub]
  exact (joint_hop hz h hb.1 hb.2.1 hi hj hb.2.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (by norm_num)) (total_nonneg _))

theorem Change.scatter (hx : Change x x' a a') (hu : 0 ≤ u) (hu' : u ≤ 1/4) (h : i ≠ j)
    (hx₀ : EndPiece i j x) (hx₁ : EndPiece i j x')
    (hi : Clear i v) (hj : Filled j v) :
    Change (Spin.direct u i j (x*v)) (Spin.direct u i j (x'*v))
      (Spin.factor u*a*total v) (Spin.factor u*a'*total v) := by
  have hb := hx₁.sub hx₀
  have he := (Spin.factor_le hu hu').1
  refine ⟨(Spin.direct_bound hu hu' h hx₀.1 hx₀.2.1 hi hj hx₀.2.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 he) (total_nonneg _)),?_⟩
  rw [← map_sub,← sub_mul,← sub_mul,← mul_sub]
  exact (Spin.direct_bound hu hu' h hb.1 hb.2.1 hi hj hb.2.2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 he) (total_nonneg _))

end Bilayer.Triplet.Cluster.Marker
