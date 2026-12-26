module

public import Bilayer.Compact.Mark

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Compact
open Function Translation

variable {w v : Pairs} {c : Chart} {n : ℕ} {z : ℝ}

/-! # Polynomial operations whose evaluation recovers the layer algebra -/

structure Part where
  deg : ℕ
  rows : Rows
  cost : ℕ

abbrev Parts := List Part

def layer (a : Part) : Layer := ⟨a.deg,table a.rows,a.cost⟩
def expand (V : Parts) : Series := V.map layer
def weigh (D j : ℕ) (T : Rows) : Part := ⟨j,T,rowsFee D j T⟩
def reweigh (D : ℕ) (V : Parts) := V.map fun a => weigh D a.deg a.rows
def minus (V : Parts) := V.map fun a => (⟨a.deg,scale (-1) a.rows,a.cost⟩ : Part)
def product (a b : Part) : Part :=
  ⟨a.deg+b.deg,tensor a.rows b.rows,productFee a.cost b.cost⟩
def mul (V W : Parts) := V.flatMap fun a => W.map (product a)
def swap (V : Parts) := V.map fun a => (⟨a.deg,switch a.rows,a.cost⟩ : Part)
def removePair (V : Parts) := V.map fun a => (⟨a.deg,contract a.rows,6*a.cost/5+1⟩ : Part)

def bond (D : ℕ) : Parts := [weigh D 0 [(1,[(origin,right)])]]
def one (D : ℕ) : Parts := [weigh D 0 [(1,[])]]
def jointP (X Y Z : Parts) := Z ++ mul X Y
def factorP (D : ℕ) (X Y Z : Parts) :=
  one D ++ bond D ++ minus X ++ minus Y ++ minus Z ++ mul X Y
def lossP (D : ℕ) (X Y Z : Parts) :=
  reweigh D (removePair Z) ++ removePair (mul X Y)
def responseP (D : ℕ) (X Y Z : Parts) :=
  minus (bond D) ++ minus (swap X) ++ minus (swap Y) ++
  swap (jointP X Y Z) ++ mul X (swap X) ++ mul Y (swap Y) ++
  minus (mul (factorP D X Y Z) (lossP D X Y Z))

theorem expand_append (V W : Parts) : expand (V++W) = expand V ++ expand W := List.map_append

theorem layer_weigh (D j : ℕ) (T : Rows) :
    layer (weigh D j T) = measure D j (table T) := by
  simp only [layer,weigh,fee_eq,measure]

theorem expand_minus (V : Parts) : expand (minus V) = signs (expand V) := by
  simp [expand,minus,signs,comp_def,layer,table_scale]

theorem expand_mul (V W : Parts) : expand (mul V W) = multiply (expand V) (expand W) := by
  induction V with
  | nil => rfl
  | cons a V ih =>
    rw [mul,List.flatMap_cons,← mul,expand_append,ih]
    simp [expand,layer,product,table_tensor,multiply,both,comp_def]

theorem expand_swap (V : Parts) : expand (swap V) = permuted (expand V) := by
  simp [expand,layer,swap,table_switch,permuted,comp_def]

theorem expand_removePair (V : Parts) : expand (removePair V) = traced (expand V) := by
  simp [expand,layer,removePair,table_contract,traced,comp_def]

theorem expand_reweigh (D : ℕ) (V : Parts) : expand (reweigh D V) = tally D (expand V) := by
  simp only [expand,reweigh,tally,List.map_map,comp_def,layer_weigh]
  rfl

theorem expand_bond (D : ℕ) : expand (bond D) = base D := by
  simp only [expand,bond,List.map_cons,List.map_nil,layer_weigh,base,table,castRow,
    decode,Prod.map,pt_origin,pt_right]

theorem expand_one (D : ℕ) : expand (one D) = idTerm D := by
  simp only [expand,one,List.map_cons,List.map_nil,layer_weigh,idTerm]
  rfl

theorem expand_response (D : ℕ) (X Y Z : Parts) :
    expand (responseP D X Y Z) = response D (expand X) (expand Y) (expand Z) := by
  simp only [responseP,response,jointP,factorP,lossP,jointSeries,factor,loss,expand_append,
    expand_minus,expand_mul,expand_swap,expand_removePair,expand_reweigh,expand_one,expand_bond]

end Bilayer.Triplet.Cluster.Diagram.Compact
