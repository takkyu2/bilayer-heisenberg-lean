module

public import Bilayer.Reduction.Difference
public import Bilayer.Reduction.Input
public import Bilayer.Reduction.Even

/-! Return from Pauli components to one staggered physical spin moment. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bands (rep)
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}


def perturb (k : ℕ) := pairCap (k/2) ((k+1)/2) / 4

theorem combine_three {x y z d R : ℝ}
    (hx : |4*d-x| ≤ R) (hy : |4*d-y| ≤ R) (hz : |4*d-z| ≤ R) :
    |(x+y+z)/12-d| ≤ R / 4 := by
  rw [abs_le] at *
  constructor <;> linarith

theorem profile_loss (hn : 0 < w.L) (ht : w.g ≤ 0.001) (k : ℕ) (z : Cell) :
    |profile w k z - Bilayer.Layer.input w.u k z| ≤ perturb k * w.g := by
  have hd (c : Dots.Dye) := piece_loss hn ht (rep z) c (k/2) ((k+1)/2)
  simp only [show k/2 + (k+1)/2 = k by omega] at hd
  have hs : |stagger (rep z)| = 1 := by
    rw [← phase_eq]
    unfold Bilayer.Layer.phase Bilayer.sublatticeSign
    split <;> norm_num
  rw [input_eq,profile,label,mul_div_assoc,← mul_sub,abs_mul,hs,one_mul,score,
    mul_comm (12:ℝ),← div_div,perturb,div_mul_eq_mul_div]
  simpa only [add_div] using! combine_three (hd .x) (hd .y) (hd .z)

theorem perturb_values : perturb 0 = 0 ∧ perturb 1 = 1/4 ∧ perturb 2 = 2.0005 ∧
    perturb 3 = 24.0120015 ∧ perturb 4 = 256.192048004 ∧ perturb 5 = 3843.841440240015 := by
  norm_num [perturb,pairCap,cap,Nat.factorial]

end Sheet
end XY.Square.Layers
