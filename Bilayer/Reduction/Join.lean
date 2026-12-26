module

public import Bilayer.Reduction.Odd
public import XXZ.TraceJoin

/-! TraceJoin on layer zero. The input and all finite combinatorial tests are shared. -/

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

theorem Covers.report (h : Covers D l) (C T : Chart) :
    Comes D (Bands.Spins.aggregate l C T) (fun w => (Bands.Spins.scale:ℝ) * Bands.Spins.margin C T (profile w)) := by
  have he := ((h.even C 0 (by decide)).add (h.even C 1 (by decide))).add (h.even C 2 le_rfl)
  have ho := ((h.odd T 1 1 (by decide)).add (h.odd T 2 3 (by decide))).add (h.odd T 3 5 le_rfl)
  filter_upwards [he.add ho] with w hw
  rw [Bands.Spins.scale,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Bands.Spins.margin,mul_assoc,
    mul_div_cancel₀ _ unit_pos.ne',Bands.Spins.evenPart,Bands.Spins.oddPart]
  simp only [mul_add]
  exact hw

end Sheet
end XY.Square.Layers
