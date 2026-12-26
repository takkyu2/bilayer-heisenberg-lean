module

public import Bilayer.Duplex.Constraint

/-! Integer evaluation of the two uses of the stationary equations. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Dots (Index testR sumR blank tile Report mulR)
open Dots.Atlas (Script Slice Pages)

def traceEdges (B : Book) (D : Index) (s : Script) (k : ℕ)
    (key : ℕ → ℕ) (image : ℕ → Dots.Tile) : List ℕ → ℕ → Report
  | [], _ => blank
  | a::l, i => sumR (testR (tile (key a) == image a) (query B D s (key a) k i))
      (traceEdges B D s k key image l (Nat.succ i))

def spanRow (B : Book) (D : Index) (s : Script) (side : Bool) (e : Constraint) (i : ℕ) :=
  let a := traceEdges B D s e.key (fun k => k/2) (straight ∘ groundEdge) e.horizontal i
  let b := traceEdges B D s e.key id (upright ∘ post) e.vertical (Nat.add i e.horizontal.length)
  bif side then sumR (mulR (500*e.final) a) (mulR (11*e.final) b) else mulR e.initial a

def combine (B : Book) (D : Index) (s : Script) (side : Bool) : List Constraint → ℕ → Report
  | [], _ => blank
  | e::l,i => sumR (spanRow B D s side e i)
      (combine B D s side l (Nat.add i (Nat.add e.horizontal.length e.vertical.length)))

theorem traceEdges_ok (B D s k key image l i) :
    Comes D (traceEdges B D s k key image l i)
      (fun w => Dots.total l fun a => full w (image a) (tile k)) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons a l ih =>
    have h : Comes D (testR (tile (key a) == image a) (query B D s (key a) k i))
        (fun w => full w (image a) (tile k)) := by
      apply Comes.test
      intro h
      have hu := query_ok B D s (key a) k i
      rw [eq_of_beq h] at hu
      exact hu
    exact h.add (ih _)

theorem spanRow_ok (B D s b e i) :
    Comes D (spanRow B D s b e i) (e.amount b) := by
  have a := traceEdges_ok B D s e.key (fun k => k/2) (straight ∘ groundEdge) e.horizontal i
  have d := traceEdges_ok B D s e.key id (upright ∘ post) e.vertical (Nat.add i e.horizontal.length)
  cases b
  · filter_upwards [a.mul e.initial] with w hw
    simpa only [spanRow,Constraint.amount,Bool.cond_false,Bool.false_eq_true,ite_false,lateral,
      Dots.total_map,Function.comp_apply] using hw
  filter_upwards [(a.mul (500*e.final)).add (d.mul (11*e.final))] with w hw
  simpa only [spanRow,Constraint.amount,Bool.cond_true,ite_true,lateral,transverse,Dots.total_map,
    Function.comp_apply] using hw

theorem combine_ok (B D s b l i) : Comes D (combine B D s b l i) (actual l b) := by
  induction l generalizing i with
  | nil => exact Eventually.of_forall fun _ => Dots.means_blank
  | cons e l ih => exact (spanRow_ok B D s b e i).add (ih _)

def testRows (D : Index) (n : ℕ) (B : Book) (v : List Constraint) (b : Bool)
    (s : Script) (l : Slice) :=
  Dots.Atlas.agrees D n l none (combine B (D ∘ l.labels) s b v 0)

def Compensation (D : Index) (n : ℕ) (p q : Pages) (c : ℕ) :=
  ∀ᶠ w in large, ∃ x y : ℝ, Amount D n p w x ∧ Amount D n q w y ∧
    |(11-500*w.g)*x+w.g*y| ≤ |w.g*(11-500*w.g)| * (c:ℝ)

variable {D : Index} {n : ℕ}

theorem collected {B v s t a b} (hv : List.all v Constraint.valid)
    (ha : testRows D n B v false s a) (hb : testRows D n B v true t b) :
    Compensation D n (Dots.Atlas.spread a) (Dots.Atlas.spread b) (costOf v) := by
  filter_upwards [relocate (E:=none) (combine_ok B (D ∘ a.labels) s false v 0) ha,
    relocate (E:=none) (combine_ok B (D ∘ b.labels) t true v 0) hb,actual_bound hv] with w hw h' hh
  exact ⟨_,_,hw,h',hh⟩

theorem Compensation.add {p q a b i j} (hp : Compensation D n p q i) (hq : Compensation D n a b j) :
    Compensation D n (Dots.Atlas.join p a) (Dots.Atlas.join q b) (Nat.add i j) := by
  filter_upwards [hp,hq] with w hw h'
  obtain ⟨x,y,hx,hy,hi⟩ := hw
  obtain ⟨u,v,hu,hv,hj⟩ := h'
  refine ⟨_,_,hx.add hu,hy.add hv,?_⟩
  rw [Nat.add_eq,Nat.cast_add,mul_add,mul_add,mul_add,add_add_add_comm]
  exact (abs_add_le ..).trans (add_le_add hi hj)

end XY.Square.Layers.Both.Atlas
