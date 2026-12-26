module

public import Bilayer.Weighted.Accounting

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # Support at a given endpoint -/

def Item.Side (c : Chart) (p r : Cell) (a : Item) :=
  usable c (table a.rows) ∧ occupied p (table a.rows) ∧ avoids r (table a.rows)

def AtSide (c : Chart) (p r : Cell) (V : Plan) := ∀ a ∈ V, a.Side c p r

def Item.Spans (c : Chart) (a : Item) :=
  usable c (table a.rows) ∧ occupied 0 (table a.rows) ∧ occupied east (table a.rows)

def Spans (c : Chart) (V : Plan) := ∀ a ∈ V, a.Spans c

variable {p r : Cell}

theorem Item.Side.one (h : a.Side c p r) (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hr : r = 0 ∨ r = east) :
    Filled (wrap n p) (a.eval n z t) ∧ Clear (wrap n r) (a.eval n z t) ∧ Isotropic (a.eval n z t) := by
  have hx := read_iso hz n (table a.rows)
  refine ⟨?_,?_,?_,?_⟩
  · rw [Filled,Item.eval,map_smul,value,filled_read n z p h.2.1]
  · rw [Clear,Item.eval,map_smul,value,clear_read hc z r hr h.1 h.2.2,smul_zero]
  · rw [Item.eval,map_smul,value,hx.1]
  intro i
  rw [Item.eval,map_smul,value,hx.2 i]

theorem Item.Side.pair (ha : a.Side c 0 east) (hb : b.Side c east 0) :
    (timesItem a b).Spans c := by
  have h := occupied_binary ha.2.1 hb.2.1
  unfold Spans timesItem
  simp only [table_tensor]
  exact ⟨usable_binary ha.1 hb.1,h⟩

def rot (a : Item) : Item := ⟨a.deg,switch a.rows,a.price⟩
def negate (a : Item) : Item := ⟨a.deg,Compact.scale (-1) a.rows,a.price⟩
def fuse (a b : Item) (f : Units → ℕ) : Item := ⟨a.deg,a.rows ++ b.rows,f⟩
def reduce (a : Item) (f : Units → ℕ) : Item := ⟨a.deg,contract a.rows,f⟩

theorem eval_rot (hc : c.Fits n) (hz : 0 < z) (t : ℝ) (ha : usable c (table a.rows)) :
    (rot a).eval n z t = shift 0 (ex n) (a.eval n z t) := by
  simp only [rot,Item.eval,value,table_switch,read_crossed hc hz ha,map_smul]

theorem eval_negate (n : ℕ) (z t : ℝ) (a : Item) :
    (negate a).eval n z t = -a.eval n z t := by
  simp [Item.eval,negate,value,table_scale,read_times]

theorem eval_fuse (n : ℕ) (z t : ℝ) (f : Units → ℕ) (h : a.deg = b.deg) :
    (fuse a b f).eval n z t = a.eval n z t + b.eval n z t := by
  simp only [fuse,Item.eval,h,value_append,smul_add]

theorem eval_reduce (hc : c.Fits n) (hz : 0 < z) (t : ℝ) (ha : a.Spans c)
    (f : Units → ℕ) : (reduce a f).eval n z t = trace z 0 (ex n) (a.eval n z t) := by
  simp only [reduce,Item.eval,value,table_contract,
    read_contraction hc hz ha.1 ha.2.1 ha.2.2,map_smul]

def seedRows : Rows := [(1,[(Compact.origin,Compact.right)])]
def seedItem := item 0 seedRows

theorem eval_seed (n : ℕ) (z t : ℝ) : seedItem.eval n z t = cord z 0 (ex n) := by
  simp only [seedItem,item,Item.eval,seedRows,value_cons,localVal,Compact.decode,Prod.map,List.map_cons,
    List.map_nil,pt_origin,pt_right,Int.cast_one,one_smul,localNet,weave_cons,weave_nil,mul_one,
    pow_zero,show value n z [] = 0 from rfl,add_zero,map_zero]
  rfl

end Bilayer.Triplet.Cluster.Diagram.Weighted
