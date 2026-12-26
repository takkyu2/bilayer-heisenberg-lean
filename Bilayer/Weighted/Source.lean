module

public import Bilayer.Weighted.Response

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}

variable {a b : Item} {V W X Y Z : Plan} {u v : BellVec n}

/-! # Input layers with independently checked anchored copies

Large degrees may use many short lists of the same degree. Each list
has its own proof of the incidence and regrouping calculations.
-/

structure Record where
  deg : ℕ
  src : Rows
  x : Rows
  y : Rows
  w : Rows

abbrev Records := List Record

def Record.raw (e : Record) : Part := ⟨e.deg,e.src,0⟩
def raw (L : Records) : Parts := L.map Record.raw
def takePlan (f : Record → Rows) (L : Records) := L.map fun e => item e.deg (f e)

def xs := takePlan Record.x
def ys := takePlan Record.y
def ws := takePlan Record.w

def anchored (c : Chart) (j : ℕ) (T : Rows) : Record :=
  ⟨j,T,
    gathered (excludes Compact.right (Compact.mark c Compact.origin T)),
    gathered (excludes Compact.origin (Compact.mark c Compact.right T)),
    gathered (includes Compact.right (Compact.mark c Compact.origin T))⟩

def initial (c : Chart) (v : List (ℕ × ℕ)) : Records :=
  (near v).map fun a => anchored c a.deg a.rows

def complete (c : Chart) (v : List (ℕ × ℕ)) (L : Records) := initial c v ++ L

def legible (c : Chart) (e : Record) : Bool :=
  let u := anchored c e.deg e.src
  accepted c Compact.origin [e.raw] && accepted c Compact.right [e.raw] &&
  eqRows u.x e.x && eqRows u.y e.y && eqRows u.w e.w &&
  (safeRows c e.x && allHave Compact.origin e.x && allMiss Compact.right e.x) &&
  (safeRows c e.y && allHave Compact.right e.y && allMiss Compact.origin e.y) &&
  (safeRows c e.w && allHave Compact.origin e.w && allHave Compact.right e.w)

def Ready (c : Chart) (L : Records) : Prop := ∀ e ∈ L, legible c e

variable {L : Records}

theorem Ready.append {M : Records} (hl : Ready c L) (hm : Ready c M) :
    Ready c (L++M) := fun e he => (List.mem_append.mp he).elim (hl e) (hm e)

theorem raw_complete (c : Chart) (v : List (ℕ × ℕ)) (L : Records) :
    raw (complete c v L) = Compact.input v (raw L) := by
  simp only [raw,complete,Compact.input,initial,List.map_append,near,List.map_map,comp_def,
    anchored,Record.raw]

theorem Ready.offsets (h : Ready c L) :
    accepted c Compact.origin (raw L) ∧ accepted c Compact.right (raw L) ∧
    priceRows (xP c 1 (raw L)) = xs L ∧ priceRows (yP c 1 (raw L)) = ys L ∧
    priceRows (zP c 1 (raw L)) = ws L := by
  simp only [accepted,raw,List.all_map,xP,yP,zP,seriesAt,priceRows,List.map_map,comp_def,
    xs,ys,ws,takePlan]
  refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_,List.map_congr_left ?_,
    List.map_congr_left ?_,List.map_congr_left ?_⟩
  all_goals
    intro a ha
    have he := h a ha
    simp only [legible,Bool.and_eq_true,eqRows_iff,accepted,List.all_cons,List.all_nil,
      and_true] at he
  · exact Bool.and_eq_true_iff.mpr he.1.1.1.1.1.1.1
  · exact Bool.and_eq_true_iff.mpr he.1.1.1.1.1.1.2
  · exact congrArg (item a.deg) he.1.1.1.1.1.2
  · exact congrArg (item a.deg) he.1.1.1.1.2
  · exact congrArg (item a.deg) he.1.1.1.2

theorem Ready.ends (h : Ready c L) :
    AtSide c 0 east (xs L) ∧ AtSide c east 0 (ys L) ∧ Spans c (ws L) := by
  have hx {T : Rows} (h₁ : allHave Compact.origin T) : occupied 0 (table T) := by
    simpa only [pt_origin] using occupied_table h₁
  have hy {T : Rows} (h₁ : allHave Compact.right T) : occupied east (table T) := by
    simpa only [pt_right] using occupied_table h₁
  refine ⟨?_,?_,?_⟩
  all_goals
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    have he := h a ha
    simp only [legible,Bool.and_eq_true] at he
  · have hv := he.1.1.2
    exact ⟨usable_table hv.1.1,hx hv.1.2,by simpa only [pt_right,item] using avoids_table hv.2⟩
  · have hv := he.1.2
    exact ⟨usable_table hv.1.1,hy hv.1.2,by simpa only [pt_origin,item] using avoids_table hv.2⟩
  exact ⟨usable_table he.2.1.1,hx he.2.1.2,hy he.2.2⟩

end Bilayer.Triplet.Cluster.Diagram.Weighted
