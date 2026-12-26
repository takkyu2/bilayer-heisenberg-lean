module

public import Bilayer.Below.Origins

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted Later9

namespace Origins
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false


theorem pair_count (j x : ℕ) : (pairsAt j x).length = j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [pairsAt,List.length_cons,ih]

def shortCode (x : ℕ) := Nat.ble (x/18446744073709551616 % 16) 1

theorem code_eq : short ∘ fromCode = shortCode := by
  funext x
  simp only [comp_apply,short,fromCode,pair_count,shortCode]

theorem compressed {c v : List ℕ} (h : (c.filter shortCode == v) = true) :
    (bundle 0 c).rows.filter short = (bundle 0 v).rows := by
  change (c.map fromCode).filter short = v.map fromCode
  rw [List.filter_map,code_eq,beq_iff_eq.mp h]


end Origins

end Bilayer.Triplet.Cluster.Diagram.Slices
