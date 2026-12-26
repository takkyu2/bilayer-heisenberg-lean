module

public import Bilayer.Reduction.Station
public import Bilayer.Reduction.Incident
public import Bilayer.Reduction.Step
public import XXZ.TraceBonds

/-! TraceBonds on layer zero. The input and all finite combinatorial tests are shared. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

theorem out_tint {B : Dots.Tile} {i : Vertex w.L} (a c) (hu : ∀ x ∈ B.2, i ≠ point w x) :
    Commute (spin i a) (part w B c) := by
  unfold part art
  apply Commute.smul_right
  generalize Dots.row _ _ _ = s
  induction s with
  | nil => simp [draw]
  | cons z l ih =>
    rw [draw]
    exact ((out_run a _ (fun _ h => hu _ (List.of_mem_zip h).1)).smul_right _).add_right ih

def pairAt (n : ℕ) (e : Bilayer.Rung n × Bool) :=
  pair (lower e.1) (lower (e.1 + Bilayer.lattice n e.2))

def planeSum (n : ℕ) := ∑ e, pairAt n e

def deriv (w : World) (A : Op (Vertex w.L)) :=
  (2:ℂ)⁻¹ • adOp (planeSum w.L) A

def partialOp (w : World) (A : Op (Vertex w.L)) (e : Bilayer.Rung w.L × Bool) :=
  (2:ℂ)⁻¹ • adOp (pairAt w.L e) A

theorem deriv_sum (w : World) (A : Op (Vertex w.L)) :
    deriv w A = ∑ e, partialOp w A e := by
  rw [deriv,planeSum,sum_ad,Finset.smul_sum]
  rfl

theorem exhaust {B : Dots.Tile} {l : List Dots.Edge} (hn : l.Nodup) (hc : Dots.covers B.2 l) (c) :
    ∀ᶠ w in large, deriv w (part w B c) =
      Dots.total l (fun e => localStep w e.1 (e.1+step e.2) (part w B c)) := by
  filter_upwards [sends hn] with w hw
  let q := partialOp w (part w B c)
  have he : Dots.total l (fun e => localStep w e.1 (e.1+step e.2) (part w B c)) =
      Dots.total (l.map (sendEdge w)) q := by
    rw [Dots.total_map]
    apply Dots.total_eq
    intro e _
    simp only [localStep,link,point,vertex,map_add,plus_step,q,partialOp,pairAt,lower,sendEdge]
  rw [he,Dots.total,← List.sum_toFinset _ hw,Finset.sum_subset (Finset.subset_univ _),deriv_sum]
  intro e _ hn'
  have hd := missing hc (mt List.mem_toFinset.mpr hn')
  have hi (a) := (out_tint (w:=w) (B:=B) a c (fun x hx => (hd x hx).1)).mul_left
    (out_tint (w:=w) (B:=B) a c (fun x hx => (hd x hx).2))
  have hh : Commute (pairAt w.L e) (part w B c) :=
    ((hi .x).add_left (hi .y)).add_left (hi .z)
  rw [partialOp,adOp,hh.eq,sub_self,smul_zero]

end Sheet
end XY.Square.Layers
