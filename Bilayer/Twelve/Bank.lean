module

public import Bilayer.Twelve.Images
public import Bilayer.Gram.FastProof

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Block.Twelve
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Packed tables for the elementary exchanges

The decoding function is arbitrary. Every decoded integer must equal
the packed sum computed by routing all balanced spin words. -/

open SquareBand.Gram

def globalWidth := 6
def widenImage (n x : ℕ) : ℤ :=
  (widen globalWidth lane (n*n) 15 x : ℤ) - (32 : ℤ) * spaced lane (n*n)

def checkImage (p : Route) (w : Mask4) (x : ℕ) : Bool :=
  widenImage p.size x == p.image w

end Bilayer.Block.Twelve
