module

public import Bilayer.Duplex.Station
public import Bilayer.Duplex.Step
public import Bilayer.Reduction.SplitPlane
public import Bilayer.Reduction.Vertical

/-! Every undirected planar bond occurs once per physical layer on large boxes. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Instrument Pulse.Axis Momentum
open Bilayer (Rung lattice)
open Bilayer.Pole (operator)
variable {w : World} {n : ℕ} {B : Dots.Tile}

def next (i : Vertex n) (d : Bool) : Vertex n := (i.1 + lattice n d,!i.2)

def planeTerm (n : ℕ) (e : Vertex n × Bool) := Bilayer.Pole.joint e.1 (next e.1 e.2)

theorem layers_sum (hn : 0 < n) : operator n 0 = ∑ e, planeTerm n e := by
  rw [Layers.Sheet.split_zero hn,Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  rw [Fintype.sum_bool (f:=fun l => ∑ d, planeTerm n ((r,l),d)),← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [Layers.Sheet.align,add_comm]
  rfl

def halfAd (i j : Vertex n) (A : Op (Vertex n)) :=
  (2:ℂ)⁻¹ • adOp (pair i j) A

theorem by_pair {i j : Vertex n} (h : i.2 ≠ j.2) (A : Op (Vertex n)) :
    (2:ℂ) • adOp (Bilayer.Pole.joint i j) A = halfAd i j A := by
  rw [pair_joint h,smul_ad,sub_ad,show adOp 1 A = 0 by simp [adOp],sub_zero,smul_smul,
    show (2:ℂ) * (1/4) = 2⁻¹ by norm_num]
  rfl

def slope (w : World) (A : Op (Vertex w.L)) :=
  (2:ℂ) • adOp (operator w.L w.g) A

def across (w : World) (A : Op (Vertex w.L)) (e : Vertex w.L × Bool) :=
  halfAd e.1 (next e.1 e.2) A

def along (w : World) (A : Op (Vertex w.L)) (r : Rung w.L) :=
  halfAd (r,false) (r,true) A

theorem slope_eq (hn : 0 < w.L) (A : Op (Vertex w.L)) :
    slope w A = (∑ e, across w A e) + (w.g:ℂ) • (∑ r, along w A r) := by
  rw [slope,Layers.Sheet.add_vertical,linear_ad,smul_add,layers_sum hn,sum_ad,Finset.smul_sum]
  congr 1
  · exact sum_congr rfl fun e _ => by_pair (by simp [next]) _
  rw [Layers.Sheet.vertical,sum_ad,Finset.smul_sum,Finset.smul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hw : Bilayer.Pole.amount w.g (r,0) = w.g := max_eq_left w.nonneg
  have he : Bilayer.Pole.term (r,0) = Bilayer.Pole.joint (r,false) (r,true) := by
    simp [Bilayer.Pole.term,Bilayer.Pole.firstSite,Bilayer.Pole.lastSite,
      Bilayer.RP.displacement]
    rw [show ((0,0):Rung w.L) = 0 from rfl, sub_zero]
  rw [hw,he,smul_ad,smul_comm,by_pair (by simp)]
  rfl

theorem remote_zero {i j : Vertex w.L} (c)
    (hi : ∀ x ∈ B.2, i ≠ point w x) (hj : ∀ x ∈ B.2, j ≠ point w x) :
    halfAd i j (part w B c) = 0 := by
  rw [halfAd,adOp,(remote c hi hj).eq,sub_self,smul_zero]


end XY.Square.Layers.Both
