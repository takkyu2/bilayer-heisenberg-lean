module

public import Bilayer.Signal.Height
public import Bilayer.Signal.Both

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Reuse the two new rows without unfolding the real-space commutators -/

namespace Height

def read : ℕ → ℕ → Bool → Lin
  | 3,3,false => r330
  | 3,3,true => r331
  | k,m,b => lookup k m b

theorem read_eq (k m : ℕ) (b : Bool) : read k m b = lookup k m b := by
  unfold read
  split
  · rw [lookup_eq,table330]
  · rw [lookup_eq,table331]
  · rfl

def write (k : ℕ) : ℕ → Band → Lin
  | _, [] => []
  | m, h::p => Lin.mul h.1 (read k m false) ++ Lin.mul h.2 (read k m true) ++
      write k (m+1) p

theorem write_eq (k m : ℕ) (B : Band) : write k m B = applyBand k m B := by
  induction B generalizing m with
  | nil => rfl
  | cons h p ih => rw [write,read_eq,read_eq,ih,applyBand]

def expanded (q : Weights) : Lin :=
  Lin.compact (Lin.diff (write 0 0 q.w ++ write 2 0 q.v) (write 3 0 q.b))

theorem expanded_eq (q : Weights) : moments q = expanded q := by
  simp only [moments,expanded,write_eq]

end Height
end Bilayer.Signal
