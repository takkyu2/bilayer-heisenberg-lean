module

public import Bilayer.Reduction.Products

/-! An explicit volume-independent error for every spin-component product. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Dots (Dye)
open scoped Matrix.Norms.L2Operator
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}


def pairCap (k l : ℕ) := ((k:ℝ)+l)*cap k*cap l/4.001

theorem chord_loss (ht : w.g ≤ 0.001) (p : Cell) (c : Dye) (k l : ℕ) :
    |chord w w.g p k l c - chord w 0 p k l c| ≤ pairCap k l * w.g := by
  let a (g : ℝ) := col g (point w 0) c k
  let b (g : ℝ) := col g (point w p) c l
  have h1 := (col_loss w.nonneg ht (point w 0) c k).adj.mul (col_pack ht (point w p) c l)
  have h2 := (col_pack (by norm_num : (0:ℝ) ≤ 0.001) (point w 0) c k).adj.mul
    (col_loss w.nonneg ht (point w p) c l)
  have he : (a w.g - a 0)ᴴ * b w.g + (a 0)ᴴ * (b w.g - b 0) =
      (a w.g)ᴴ * b w.g - (a 0)ᴴ * b 0 := by
    rw [conjTranspose_sub,sub_mul,mul_sub]; abel
  have hv := (Bilayer.Layer.ev_le w.ground.1 _).trans (h1.add h2).le
  change |(ev w.ψ ((a w.g - a 0)ᴴ * b w.g + (a 0)ᴴ * (b w.g - b 0))).re| ≤
    loss w.g k * cap l + cap k * loss w.g l at hv
  rw [he,ev_sub,Complex.sub_re] at hv
  refine hv.trans (le_of_eq ?_)
  unfold pairCap loss
  ring

theorem piece_loss (hn : 0 < w.L) (ht : w.g ≤ 0.001) (p : Cell) (c : Dye) (k l : ℕ) :
    |4 * Bilayer.Dynamic.data w.u (point w 0) (point w p) (k+l) -
      pieceCost w p k l c / 2^(k+l)| ≤ pairCap k l * w.g := by
  rw [← full_chord w p c,zero_chord hn p c,mul_div_cancel_left₀ _ (by positivity)]
  exact chord_loss ht p c k l

end Sheet
end XY.Square.Layers
