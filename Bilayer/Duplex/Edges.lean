module

public import Bilayer.Duplex.Lattice

/-! The sites of an edge and the list of incident bonds in the packed coordinates. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Bilayer (Rung lattice wrap)
variable {w : World} {B : Dots.Tile}

def advance (b : Bool) (x : Cell) := drift (step b) x
def retreat (b : Bool) (x : Cell) := drift (-step b) x

theorem restore_step (d x) : advance d (retreat d x) = x := by
  obtain ⟨p,l,rfl⟩ := cases_site x
  simp [advance,retreat]

theorem adv (w : World) (d x) : point w (advance d x) = next (point w x) d := by
  obtain ⟨p,l,rfl⟩ := cases_site x
  simp only [advance,drift_join,point,vertex,project,select,map_add,Layers.plus_step,next,
    add_comm (lattice w.L d) (wrap w.L p),Bilayer.change_shade (Bilayer.tone_lattice _ _)]
  cases l <;> simp

def sendEdge (w : World) (e : Dots.Edge) : Vertex w.L × Bool := (point w e.1,e.2)

def covers (s : List Cell) (l : List Dots.Edge) :=
  s.all fun x => [false,true].all fun d =>
    l.contains (x,d) && l.contains (retreat d x,d)

def crosses (s v : List Cell) := s.all fun x => v.contains (proj x)

theorem send_nodup {l : List Dots.Edge} (h : l.Nodup) :
    ∀ᶠ w in large, (l.map (sendEdge w)).Nodup := by
  have hi : ∀ᶠ w in large, ∀ a ∈ l, ∀ b ∈ l, point w a.1 = point w b.1 → a.1 = b.1 := by
    refine Dots.all_in fun a _ => Dots.all_in fun b _ => ?_
    by_cases he : a.1 = b.1
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [apart he] with w hw h' using False.elim (hw h')
  filter_upwards [hi] with w hw
  exact h.map_on fun a ha b hb he => Prod.ext (hw a ha b hb (congrArg Prod.fst he))
    (congrArg (fun z : Vertex w.L × Bool => z.2) he)

theorem next_inj {n d} : Function.Injective (fun i : Vertex n => next i d) := by
  rintro ⟨p,b⟩ ⟨q,c⟩ h
  simpa [next] using h

theorem missing {s l} {e : Vertex w.L × Bool} (h : covers s l) (he : e ∉ l.map (sendEdge w))
    (x) (hx : x ∈ s) : e.1 ≠ point w x ∧ next e.1 e.2 ≠ point w x := by
  have hu := List.all_eq_true.mp (List.all_eq_true.mp h x hx) e.2 (by cases e.2 <;> simp)
  simp only [Bool.and_eq_true,List.contains_iff_mem] at hu
  constructor
  · intro h'
    exact he (List.mem_map.mpr ⟨_,hu.1,Prod.ext h'.symm rfl⟩)
  intro h'
  refine he (List.mem_map.mpr ⟨_,hu.2,Prod.ext ?_ rfl⟩)
  apply next_inj (d:=e.2)
  change next (point w (retreat e.2 x)) e.2 = _
  rw [← adv,restore_step]
  exact h'.symm

theorem horizontal_sum {l : List Dots.Edge} (hn : l.Nodup) (hc : covers B.2 l) (c) :
    ∀ᶠ w in large, (∑ e, across w (part w B c) e) =
      Dots.total l (fun e => Sheet.localStep w e.1 (advance e.2 e.1) (part w B c)) := by
  filter_upwards [send_nodup hn] with w hw
  have he : Dots.total l (fun e => Sheet.localStep w e.1 (advance e.2 e.1) (part w B c)) =
      Dots.total (l.map (sendEdge w)) (across w (part w B c)) := by
    rw [Dots.total_map]
    apply Dots.total_eq
    intro e _
    rw [Sheet.localStep,link,adv]
    rfl
  rw [he,Dots.total,← List.sum_toFinset _ hw]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro e _ hh
  have hd := missing hc (mt List.mem_toFinset.mpr hh)
  exact remote_zero c (fun _ hx => (hd _ hx).1) (fun _ hx => (hd _ hx).2)

theorem cross_nodup {v : List Cell} (h : v.Nodup) :
    ∀ᶠ w in large, (v.map (wrap w.L)).Nodup := by
  have hi : ∀ᶠ w in large, ∀ a ∈ v, ∀ b ∈ v, wrap w.L a = wrap w.L b → a = b :=
    Dots.all_in fun a _ => Dots.all_in fun b _ => Layers.wrap_local _ _
  filter_upwards [hi] with w hw using h.map_on hw

theorem aligned (w : World) (p : Cell) (A) :
    Sheet.localStep w (join p false) (join p true) A = along w A (wrap w.L p) := by
  rw [Sheet.localStep,link]
  simp only [point,vertex,project,select,Bool.xor_true,Bool.xor_false,along,halfAd]
  cases Bilayer.shade (wrap w.L p)
  · rfl
  rw [Layers.pair_symm]
  rfl

theorem rung_sum {v : List Cell} (hn : v.Nodup) (hc : crosses B.2 v) (c) :
    ∀ᶠ w in large, (∑ r, along w (part w B c) r) =
      Dots.total v (fun p => Sheet.localStep w (join p false) (join p true) (part w B c)) := by
  filter_upwards [cross_nodup hn] with w hw
  simp_rw [aligned]
  change _ = (v.map (along w (part w B c) ∘ wrap w.L)).sum
  rw [← List.map_map,← List.sum_toFinset _ hw]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) ?_
  intro r _ hh
  have he (b) (x) (hx : x ∈ B.2) : (r,b) ≠ point w x := by
    intro hi
    exact hh (List.mem_toFinset.mpr (List.mem_map.mpr ⟨proj x,
      List.contains_iff_mem.mp (List.all_eq_true.mp hc x hx),(congrArg Prod.fst hi).symm⟩))
  exact remote_zero c (he false) (he true)


end XY.Square.Layers.Both
