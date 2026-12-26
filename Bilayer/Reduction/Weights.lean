module

public import Bilayer.Reduction.World
public import Bilayer.Layer.Origin

/-! Absolute sums of all weights in the one-layer dual used for the perturbation. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bands Bands.Ledger Bands.Spins
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}


set_option maxRecDepth 120000
set_option maxHeartbeats 0
set_option Elab.async false

def evMass (C : Chart) (k : ℕ) :=
  Dots.total (List.range 26) fun i => Dots.total (List.range 26) fun j => (C k i j).natAbs
def odMass (T : Chart) (s k : ℕ) :=
  Dots.total (cells k) fun z => (Bands.Spins.price T s z).natAbs

theorem abs_cast (a : ℤ) : (a.natAbs:ℝ) = |(a:ℝ)| := by
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem evMass_eq (C : Chart) (k : ℕ) :
    (evMass C k:ℝ) = ∑ i ∈ range 26, ∑ j ∈ range 26, |(C k i j:ℝ)| := by
  simp only [evMass,total_range,Nat.cast_sum,abs_cast]

theorem odMass_eq (T : Chart) (s k : ℕ) :
    (odMass T s k:ℝ) = ∑ z ∈ disc k, |(Bands.Spins.price T s z:ℝ)| := by
  rw [odMass,Dots.total,← List.sum_toFinset _ (cell_ok k),cell_mem]
  simp only [Nat.cast_sum,abs_cast]

theorem ev_exact :
    evMass Singlet.terms 0 = 68541438910355262773 ∧
    evMass Singlet.terms 1 = 9036756548414982168 ∧
    evMass Singlet.terms 2 = 66441358219334793 := by decide +kernel

theorem od_exact :
    odMass (unroll Singlet.result.1) 1 1 = 7661682118121282518 ∧
    odMass (unroll Singlet.result.1) 2 3 = 3196599460615868456 ∧
    odMass (unroll Singlet.result.1) 3 5 = 90266211421477003 := by decide +kernel

end Sheet
end XY.Square.Layers
