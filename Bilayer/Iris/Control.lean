module

public import Bilayer.Duplex.Connection
public import Bilayer.Iris.Trace.Basis2
public import Bilayer.Iris.Trace.Basis3
public import Bilayer.Iris.Trace.Basis4
public import Bilayer.Iris.Trace.Basis5

/-! Uniform absolute bounds for the coefficients of rung degree two through five. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Sheet.Trace
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem bounded2 : control basis2 := by
  unfold control
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem bounded3 : control basis3 := by
  unfold control
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem bounded4 : control basis4 := by
  unfold control
  decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 100000000 in
theorem bounded5 : control basis5 := by
  unfold control
  decide +kernel

end XY.Square.Layers.Both.Sheet.Trace
