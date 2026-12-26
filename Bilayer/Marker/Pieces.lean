module

public import Bilayer.Marker.Linear
public import Bilayer.Corner.Open

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}


variable {w v x' y' : Poly R} {a a' b b' c c' z u : ℝ}

def both (z u : ℝ) (i j : R) (x : Poly R) := joint i j x + deposit z u i j

def remnant (z u : ℝ) (i j : R) (x v : Poly R) :=
  bill z u i j x v - pairOp z i j v - sink z j i (single j i x * v)

theorem pieces (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1) (u : ℝ)
    (hi : Filled i v) (hj : Clear j v) :
    remnant z u i j x v =
      let X := single i j x
      let Y := single j i x
      let Z := both z u i j x
      let F := balance z u i j x
      (-hops z i j X v) + ((Y*X-Z-Y-X)*sink z j i (Y*v) + Spin.direct u j i (Y*v)) -
        (F*v-Y*(F*v)) := by
  dsimp only
  let Y := single j i x
  have hv := (single_filled j i x).mul v
  have hv' := hi.mul_right Y
  have hs := (pair_double hz h.symm hv hv').1
  let t := pairOp z j i (Y*v)
  have he : localInverse j i x * t - (credit u:ℂ) • (Y*v) - away j t =
      (localInverse j i x - deposit z u j i - 1) * away j t + Spin.direct u j i (Y*v) := by
    conv_lhs => lhs; lhs; rhs; rw [← split_hit j t]
    rw [mul_add,inverse_both (filled_hit _ _) hs,sub_mul,one_mul,sub_mul,
      Spin.direct_eq hz h.symm hv hv',recoil]
    unfold t
    abel
  have hp : localInverse j i x - deposit z u j i - 1 =
      Y*single i j x - both z u i j x - Y - single i j x := by
    rw [inverse_pair,reverseDouble,both,joint_symm hx j i,deposit_swap h.symm]
    unfold Y
    abel
  rw [hp] at he
  rw [remnant,free_formula hz h hx u hi hj,inverse_symm hx i j]
  change _ = -hops z i j _ _ + ((_)*away j t + Spin.direct u j i (Y*v)) - _
  rw [← he]
  unfold t Y hops sink balance
  simp only [LinearMap.comp_apply,pair_swap h.symm,add_mul,one_mul,smul_mul_assoc,
    mul_add,mul_smul_comm]
  abel

end Bilayer.Triplet.Cluster.Marker
