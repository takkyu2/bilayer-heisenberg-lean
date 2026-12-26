module

public import Bilayer.Weighted.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

variable {L : Records} {k : ℕ} {F : ℕ → Rows}

/-! # Small independent merges of long intermediate tables

Output buckets can be split at arbitrary positions. The two inputs
need not use the same length or have correctly ordered keys.
-/

def MergeOK (A B C : Rows) : Prop :=
  ∀ n z, value n z C = value n z A + value n z B

variable {A B C D E F' : Rows} {P : List Rows}

theorem MergeOK.checked (h : eqRows (merge A B) C) : MergeOK A B C := by
  intro n z
  rw [← (eqRows_iff _ _).mp h,value_merge,value_append]

theorem MergeOK.cat (h : MergeOK A B C) (h' : MergeOK D E F') :
    MergeOK (A++D) (B++E) (C++F') := by
  intro n z
  rw [value_append,value_append,value_append,h n z,h' n z]
  abel

theorem merge_parts (r : ℕ) (ha : Represents c (P.take r) A)
    (hb : Represents c (P.drop r) B) (h : MergeOK A B C) : Represents c P C := by
  intro n hc hs z hz
  rw [h n z,map_add,map_add,ha hc hs hz,hb hc hs hz,← map_add,← map_add,
    ← value_append,← List.flatten_append,List.take_append_drop]

theorem merge_rows (r : ℕ) (ha : Represents c [P.flatten.take r] A)
    (hb : Represents c [P.flatten.drop r] B) (h : MergeOK A B C) : Represents c P C := by
  intro n hc hs z hz
  rw [h n z,map_add,map_add,ha hc hs hz,hb hc hs hz,← map_add,← map_add,← value_append]
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil,List.take_append_drop]

end Bilayer.Triplet.Cluster.Diagram.Weighted
