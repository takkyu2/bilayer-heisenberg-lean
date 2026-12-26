module

public import Bilayer.Paths.Gain

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Paths
open Function Translation Spin Corner


variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j f k : R} {x y : Poly R} {M : Finset R}
variable {z u A B : ℝ}

/-! # Splitting a hop among at most eight contributions -/

def piece (i k : R) (x : Poly R) :=
  ((1/16:ℝ):ℂ) • pull (Equiv.swap i k) x

variable {v : ℝ}

theorem piece_total (i k : R) (x : Poly R) : total (piece i k x) = total x/16 := by
  rw [piece,total_smul,Cluster.total_pull]
  norm_num [Complex.norm_real]
  ring

theorem opposite (hz : 0 < z) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (hx : Lies M x)
    (hi : i ∈ M) (hj : j ∈ M) (hij : i ≠ j) (hk : k ∉ M) :
    total (innerPart z i j (deposit z v j k) x - piece i k x) +
      bonus v (total (tracePair i j x)) (total x) ≤ total x/16 := by
  have hik := ne_of_mem_of_not_mem hi hk
  have hjk := ne_of_mem_of_not_mem hj hk
  rw [inner_move hz hij hjk (hx.filled hi) (hx.filled hj),Corner.restore hij hik hjk hx hk,piece,
    ← map_smul,← map_smul,← map_sub,Cluster.total_pull]
  exact against hij hv hv' hx hi hj

end Bilayer.Triplet.Cluster.Paths
