module

public import Bilayer.Seventh.Preserve.Keep
public import Bilayer.Seventh.Points

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Preserve
open Function Translation Diagram.Compact Weighted Overlap Slices

variable {j k m n : ℕ} {A B C D X Y Z H : Plan}

open Stamp Slices.Wide7

private def extra := [row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64]

theorem extension : Extend 6 stock Wide6.stock := by
  refine ⟨extra,?_,?_⟩
  · unfold stock Wide6.stock complete added
    rw [List.append_assoc]
    rfl
  · intro e he
    exact of_decide_eq_true (List.all_eq_true.mp
      (show extra.all (fun v => decide (6 < v.deg)) = true by decide +kernel) e he)

theorem prefix_data (k : ℕ) (hk : k ≤ 5) : localData k = Wide6.localData k := by
  interval_cases k <;> rfl

theorem previous : Extend 5 stock Wide6.stock := by
  obtain ⟨N,h,hN⟩ := extension
  exact ⟨N,h,fun e he => by have := hN e he; omega⟩

theorem common_sides (f : Record → Rows) :
    Agree 5 (bands 7 (takePlan f stock)) (bands 6 (takePlan f Wide6.stock)) :=
  (previous.low f).banded (by decide) (by decide)

theorem fresh_sides (f : Record → Rows) :
    Agree 5 (fresh 7 (takePlan f stock)) (fresh 6 (takePlan f Wide6.stock)) :=
  (common_sides f).price

theorem pos_same : Agree 5 Long.pos' Long.pos :=
  agree_channel origin right nearPairs (by decide : 5 ≤ 6) le_rfl prefix_data
    (fresh_sides Record.x) (fresh_sides Record.y) (fresh_sides Record.w)

theorem neg_same : Agree 5 Long.neg' Long.neg :=
  agree_channel right origin nearPairs (by decide : 5 ≤ 6) le_rfl prefix_data
    (fresh_sides Record.x) (fresh_sides Record.y) (fresh_sides Record.w)

end Bilayer.Triplet.Cluster.Diagram.Preserve
