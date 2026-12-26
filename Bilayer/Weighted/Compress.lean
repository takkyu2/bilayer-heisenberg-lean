module

public import Bilayer.Weighted.HopPrice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # Regrouping the low degrees without touching the high-degree products -/

def layerRows (j : ℕ) (V : Plan) : Rows := V.flatMap fun a =>
  if Nat.beq a.deg j then a.rows else []

def later (m : ℕ) (V : Plan) := V.filter fun a => Nat.ble (m+1) a.deg

def early (m : ℕ) (F : ℕ → Rows) : Plan := (List.range (m+1)).map fun j => item j (F j)
def rebuild (m : ℕ) (F : ℕ → Rows) (V : Plan) := early m F ++ later m V

def LocalMatch (m : ℕ) (F : ℕ → Rows) (V : Plan) :=
  ∀ j ≤ m, ∀ (n : ℕ) (z : ℝ), value n z (F j) = value n z (layerRows j V)

variable {F : ℕ → Rows}

theorem select_realize (s : Units) (j : ℕ) (V : Plan) :
    select j (realize s V) = layerRows j V := by
  simp only [select,realize,List.flatMap_map,Item.atRate,layerRows]

theorem later_realize (s : Units) (m : ℕ) (V : Plan) :
    upper m (realize s V) = realize s (later m V) := by
  simp only [upper,realize,List.filter_map,comp_def,Item.atRate,later]

theorem early_eq (n : ℕ) (z t : ℝ) (F : ℕ → Rows) (m : ℕ) :
    interpret n z t (early m F) = ∑ j ∈ range (m+1), ((t:ℂ)^j) • value n z (F j) := by
  simp only [interpret,early,List.map_map,comp_def,Item.eval,item]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

theorem LocalMatch.of_gather
    (h : ∀ j ≤ m, eqRows (gathered (layerRows j V)) (F j)) : LocalMatch m F V := by
  intro j hj n z
  rw [← (eqRows_iff _ _).mp (h j hj),value_gathered]

theorem LocalMatch.recover (h : LocalMatch m F V) (n : ℕ) (z t : ℝ) :
    interpret n z t (rebuild m F V) = interpret n z t V := by
  have he := split_degree n z t (runPlan sampleRate V) m
  rw [calc_eq] at he
  simp only [runPlan,← table_select,select_realize,← expand_upper,later_realize] at he
  rw [he,rebuild,calc_join,early_eq,← calc_eq sampleRate n z t (later m V)]
  apply congrArg (· + _)
  refine sum_congr rfl fun j hj => ?_
  rw [h j (Nat.le_of_lt_succ (mem_range.mp hj))]
  rfl

theorem paid_rebuild (hr : Domain s z t) (h : Paid s n z t V) (m : ℕ) (F : ℕ → Rows) :
    Paid s n z t (rebuild m F V) := by
  refine Paid.append ?_ (fun a ha => h a (List.mem_filter.mp ha).1)
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact item_paid hr _ _ _

end Bilayer.Triplet.Cluster.Diagram.Weighted
