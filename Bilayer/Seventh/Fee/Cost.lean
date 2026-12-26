module

public import Bilayer.Stamp.Factory

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker

variable {s : Weighted.Units} {X Y Z H : Plan}

/-! An upper bound charged after order j depends only on the list of
orders and prices. The large products of rows need not be duplicated. -/

def prices (s : Weighted.Units) (X : Plan) := X.map (fun a => (a.deg,a.price s))

def blendPrice (a b : ℕ × ℕ) := (a.1+b.1,productFee a.2 b.2)

def multiplyPrices (V W : List (ℕ × ℕ)) :=
  V.flatMap fun a => W.map (blendPrice a)

theorem prices_append (s : Weighted.Units) (X Y : Plan) :
    prices s (X++Y) = prices s X ++ prices s Y := List.map_append

theorem prices_mul (s : Weighted.Units) (X Y : Plan) :
    prices s (timesPlan X Y) = multiplyPrices (prices s X) (prices s Y) := by
  simp only [prices,timesPlan,multiplyPrices,List.map_flatMap,List.flatMap_map,
    List.map_map,comp_def,timesItem,blendPrice]

theorem prices_rename (s : Weighted.Units) (f : ℕ → ℕ) (X : Plan) :
    prices s (X.map (rename f)) = prices s X := by
  simp [prices,rename,comp_def]

theorem prices_flip (s : Weighted.Units) (X : Plan) :
    prices s (flipSign X) = prices s X := by
  simp [prices,flipSign,comp_def]

theorem prices_rotate (s : Weighted.Units) (X : Plan) :
    prices s (rotateEnds X) = prices s X := by
  simp [prices,rotateEnds,comp_def]

theorem prices_leg (s : Weighted.Units) (p r : ℕ) : prices s (legPlan p) = prices s (legPlan r) := rfl

theorem prices_stencil (p r : ℕ) (v : List (ℕ × ℕ)) (h : prices s X = prices s Y) (Z H : Plan) :
    prices s (stencil p r v X Y Z H) = prices s (stencil r p v Y X Z H) := by
  simp only [stencil,prices_append,prices_mul,prices_flip,prices_rotate,inject,sent,prices_rename,
    correction,h]
  rfl

theorem later_price (s : Weighted.Units) (j : ℕ) (X : Plan) :
    sumPlan s (later j X) =
      (((prices s X).filter fun e => Nat.ble (j+1) e.1).map Prod.snd).sum := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    by_cases h : j+1 ≤ a.deg <;> simp [sumPlan,later,prices,h,Nat.ble_eq] at ih ⊢ <;> exact ih

end Bilayer.Triplet.Cluster.Stamp
