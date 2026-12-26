module

public import Bilayer.Weighted.Units

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

/-! # Deferring the choice of weights until after the signed addition -/

structure Item where
  deg : ℕ
  rows : Rows
  price : Units → ℕ

abbrev Plan := List Item

def Item.atRate (a : Item) (s : Units) : Part := ⟨a.deg,a.rows,a.price s⟩

def realize (s : Units) (V : Plan) : Parts := V.map fun a => a.atRate s
def runPlan (s : Units) (V : Plan) := Compact.expand (realize s V)

def item (j : ℕ) (T : Rows) : Item := ⟨j,T,fun s => amount s j T⟩

def priceRows (T : Parts) : Plan := T.map fun a => item a.deg a.rows

def flipSign (V : Plan) := V.map fun a => (⟨a.deg,Compact.scale (-1) a.rows,a.price⟩ : Item)
def rotateEnds (V : Plan) := V.map fun a => (⟨a.deg,switch a.rows,a.price⟩ : Item)

def timesItem (a b : Item) : Item :=
  ⟨a.deg + b.deg,Compact.tensor a.rows b.rows,fun s => productFee (a.price s) (b.price s)⟩

def timesPlan (V W : Plan) : Plan := V.flatMap fun a => W.map (timesItem a)

theorem runPlan_append (s : Units) (V W : Plan) :
    runPlan s (V++W) = runPlan s V ++ runPlan s W := by simp [runPlan,realize,expand_append]

theorem runPlan_flip (s : Units) (V : Plan) :
    runPlan s (flipSign V) = signs (runPlan s V) := by
  rw [runPlan,runPlan,← expand_minus]
  simp only [realize,flipSign,minus,List.map_map,comp_def,Item.atRate]

theorem runPlan_rotate (s : Units) (V : Plan) :
    runPlan s (rotateEnds V) = permuted (runPlan s V) := by
  rw [runPlan,runPlan,← expand_swap]
  simp only [realize,rotateEnds,Compact.swap,List.map_map,comp_def,Item.atRate]

theorem runPlan_times (s : Units) (V W : Plan) :
    runPlan s (timesPlan V W) = multiply (runPlan s V) (runPlan s W) := by
  rw [runPlan,runPlan,runPlan,← expand_mul]
  simp only [realize,timesPlan,Compact.mul,List.map_flatMap,List.flatMap_map,List.map_map,
    comp_def,Item.atRate,timesItem,Compact.product]

theorem val_item (s : Units) (n j : ℕ) (z t : ℝ) (T : Rows) :
    (layer ((item j T).atRate s)).val n z t = ((t:ℂ)^j) • value n z T := rfl

theorem valid_item (h : Domain s z t) (n j : ℕ) (T : Rows) :
    total ((layer ((item j T).atRate s)).val n z t) ≤ cash (amount s j T) := by
  rw [val_item,total_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h.nonneg]
  exact amount_le h j T

theorem valid_cost (hr : Domain s z t) (n : ℕ) (T : Parts) :
    Valid n z t (runPlan s (priceRows T)) := by
  intro a ha
  simp only [runPlan,priceRows,Compact.expand,realize,List.map_map,comp_def] at ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact valid_item hr _ _ _

theorem calc_cost (s : Units) (n : ℕ) (z t : ℝ) (T : Parts) :
    calcSum n z t (runPlan s (priceRows T)) = calcSum n z t (Compact.expand T) := by
  simp only [runPlan,Compact.expand,realize,priceRows,calcSum,List.map_map,comp_def,Layer.val,
    layer,Item.atRate,item]

end Bilayer.Triplet.Cluster.Diagram.Weighted
