module

public import Bilayer.Weighted.Compress

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # The total edge formula with contracted low degrees regrouped -/

def cutOne (a : Item) := item a.deg (contract a.rows)
def cutZ (Z : Plan) := Z.map cutOne

def rawLoss (X Y Z : Plan) := cutZ Z ++ couple erase X Y
def correction (X Y Z : Plan) := flipSign X ++ flipSign Y ++ flipSign Z ++ timesPlan X Y

def columnPlan (m : ℕ) (F : ℕ → Rows) (X Y Z : Plan) : Plan :=
  let H := rebuild m F (rawLoss X Y Z)
  flipSign [seedItem] ++ flipSign (rotateEnds X) ++ flipSign (rotateEnds Y) ++
    rotateEnds Z ++ couple scatter X Y ++ hops X ++ hops Y ++
    flipSign (timesPlan [seedItem] (cutZ Z)) ++ flipSign H ++
    flipSign (timesPlan (correction X Y Z) H)

theorem eval_cutZ (hc : c.Fits n) (hz : 0 < z) (t : ℝ) (h : Spans c Z) :
    interpret n z t (cutZ Z) = trace z 0 (ex n) (interpret n z t Z) := by
  simp only [interpret,cutZ,List.map_map,comp_def,map_list_sum]
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  exact eval_reduce hc hz t (h a ha) (fun s => amount s a.deg (contract a.rows))

theorem paid_cutZ (hr : Domain s z t) (n : ℕ) (Z : Plan) :
    Paid s n z t (cutZ Z) := by
  intro e he
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp he
  exact item_paid hr _ _ _

theorem eval_loss (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z) :
    interpret n z t (rawLoss X Y Z) = trace z 0 (ex n)
      (interpret n z t Z + interpret n z t X * interpret n z t Y) := by
  rw [rawLoss,calc_join,eval_cutZ hc hz t hw,eval_erased hc hz t hx hy,map_add]

variable {F : ℕ → Rows}

theorem calc_column (hc : c.Fits n) (hz : 0 < z) (t : ℝ)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z)
    (hF : LocalMatch m F (rawLoss X Y Z)) :
    interpret n z t (columnPlan m F X Y Z) =
      twice z 0 (ex n) (interpret n z t X) (interpret n z t Y) (interpret n z t Z) := by
  have ax : ∀ a ∈ X, usable c (table a.rows) := fun a ha => (hx a ha).1
  have ay : ∀ a ∈ Y, usable c (table a.rows) := fun a ha => (hy a ha).1
  have az : ∀ a ∈ Z, usable c (table a.rows) := fun a ha => (hw a ha).1
  simp only [columnPlan,correction,calc_join,calc_minus',calc_turn hc hz t ax,
    calc_turn hc hz t ay,calc_turn hc hz t az,eval_scattered hc hz t hx hy,calc_hops hc hz t ax,
    calc_hops hc hz t ay,calc_product',hF.recover,eval_loss hc hz t hx hy hw,
    eval_cutZ hc hz t hw,calc_cons',calc_empty,add_zero,eval_seed,twice,map_add]
  ring

theorem paid_column (hc : c.Fits n) (hr : Domain s z t)
    (hx : AtSide c 0 east X) (hy : AtSide c east 0 Y) (hw : Spans c Z)
    (hu : Paid s n z t X) (hv : Paid s n z t Y) (hz : Paid s n z t Z)
    (m : ℕ) (F : ℕ → Rows) : Paid s n z t (columnPlan m F X Y Z) := by
  have px := hu.turn hc hr.pos (fun a ha => (hx a ha).1)
  have py := hv.turn hc hr.pos (fun a ha => (hy a ha).1)
  have pz := hz.turn hc hr.pos (fun a ha => (hw a ha).1)
  obtain ⟨p₁,p₂⟩ := paid_matched hc hr hx hy hu hv
  have sx := paid_hops hc hr.pos (Or.inl ⟨rfl,rfl⟩) hx hu
  have sy := paid_hops hc hr.pos (Or.inr ⟨rfl,rfl⟩) hy hv
  have pm : Paid s n z t [seedItem] := by
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact item_paid hr _ _ _
  have pf := paid_cutZ hr n Z
  have ph := paid_rebuild hr (pf.append p₁) m F
  have pc : Paid s n z t (correction X Y Z) := ((hu.neg.append hv.neg).append hz.neg).append (hu.mul hv)
  exact ((((((((pm.neg.append px.neg).append py.neg).append pz).append p₂).append sx).append sy).append
    (pm.mul pf).neg).append ph.neg).append (pc.mul ph).neg

end Bilayer.Triplet.Cluster.Diagram.Weighted
