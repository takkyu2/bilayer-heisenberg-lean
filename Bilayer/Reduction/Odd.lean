module

public import Bilayer.Reduction.Even
public import XXZ.TraceCells

/-! TraceCells on layer zero. The input and all finite combinatorial tests are shared. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
open Bands.Ledger Bands.Factor
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

variable {D : Dots.Index} {l : List Bands.Spins.Term}

theorem Covers.odd (h : Covers D l) (T : Chart) (s n : ℕ) (hn : n ≤ 5) :
    Comes D (Bands.Spins.oddReport l T s n) (fun w => 384 * Bands.Spins.oddSum T (profile w) s n) := by
  have he (w) : 384 * Bands.Spins.oddSum T (profile w) s n =
      Dots.total (Bands.Spins.cells n) (fun z => 384 * ((Bands.Spins.price T s z:ℝ) * profile w n z)) := by
    rw [Bands.Spins.cell_sum,Bands.Spins.oddSum,mul_sum]
  simp only [he,Bands.Spins.oddReport]
  apply collect_ok (f:=fun w z => 384 * ((Bands.Spins.price T s z:ℝ) * profile w n z))
  exact fun z _ => h.unit hn z _

end Sheet
end XY.Square.Layers
