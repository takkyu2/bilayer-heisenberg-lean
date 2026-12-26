module

public import Bilayer.Range.Seal0
public import Bilayer.Range.Seal1
public import Bilayer.Range.Seal2
public import Bilayer.Range.Seal3
public import Bilayer.Range.Seal4

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep


theorem sound (d : Fin 5) : (plate (isRung d)).Sound (atlas d) := by
  fin_cases d
  · exact proof0
  · exact proof1
  · exact proof2
  · exact proof3
  · exact proof4

end Bilayer.Range
