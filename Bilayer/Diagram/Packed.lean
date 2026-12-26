module

public import Bilayer.Diagram.Recover

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Compact storage for candidate matchings

No claim about the source of these integers is needed. The decoded
list defines a polynomial, and the exact residual checker acts on it.
A point uses two signed coordinates biased by 32. A matching uses 24
bits per pair. The low 68 bits hold the signed coefficient and length. -/

def unpackPoint (x : ℕ) : Cell := (((x/64%64:ℕ):ℤ)-32,((x%64:ℕ):ℤ)-32)

def unpackPairs : ℕ → ℕ → Net
  | 0, _ => []
  | k+1, x => (unpackPoint x,unpackPoint (x/4096)) :: unpackPairs k (x/16777216)

def unpack (x : ℕ) : Entry :=
  let a : ℤ := (x/2 % 9223372036854775808 : ℕ)
  (if x%2 = 0 then a else -a,unpackPairs (x/18446744073709551616 % 16)
    (x/295147905179352825856))

def packet (d : ℕ) (v : List ℕ) : Layer := ⟨d,v.map unpack,0⟩

def primary (v : List (ℕ × ℕ)) : Series :=
  v.map fun e => ⟨e.1,[((e.2:ℤ),[(0,east)])],0⟩

def full (v : List (ℕ × ℕ)) (A : Series) := primary v ++ A

end Bilayer.Triplet.Cluster.Diagram
