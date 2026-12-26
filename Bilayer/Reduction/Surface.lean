module

public import Bilayer.Reduction.Station
public import Bilayer.Bonds

/-! Separate the two sheets of the stationary equation. Only one sheet supports the probe. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer (Rung shade wrap cost lattice layerSite layerBond)

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {B : Dots.Tile}

theorem pair_symm (i j : Vertex n) : pair i j = pair j i := by
  by_cases h : i = j
  · rw [h]
  simp only [pair,(separate h .x .x).eq,(separate h .y .y).eq,(separate h .z .z).eq]

def field (w : World) (B : Dots.Tile) (i j : Vertex w.L) :=
  (ev w.ψ (pair i j * part w B .z)).re

def lower (r : Bilayer.Rung n) : Vertex n := (r, Bilayer.shade r)
def upper (r : Bilayer.Rung n) : Vertex n := (r, !Bilayer.shade r)

def planar (w : World) (B : Dots.Tile) (e : Bilayer.Rung w.L × Bool) :=
  field w B (lower e.1) (lower (e.1 + Bilayer.lattice w.L e.2))

def rung (w : World) (B : Dots.Tile) (r : Bilayer.Rung w.L) :=
  field w B (r,false) (r,true)

theorem above_left (r : Bilayer.Rung w.L) (x : Cell) : upper r ≠ point w x := by
  intro he
  have hh : r = Bilayer.wrap w.L x := congrArg Prod.fst he
  subst r
  have hh : (!Bilayer.shade (Bilayer.wrap w.L x)) = Bilayer.shade (Bilayer.wrap w.L x) := congrArg Prod.snd he
  cases h : Bilayer.shade (Bilayer.wrap w.L x) <;> simp [h] at hh

theorem upper_drop (ha : (part w B .z)ᴴ = -part w B .z)
    (r : Bilayer.Rung w.L) (d : Bool) :
    Bilayer.layerBond w.L w.g (field w B) r (r + Bilayer.lattice w.L d) = planar w B (r,d) := by
  let t := r + Bilayer.lattice w.L d
  have h : upper r ≠ upper t := fun he =>
    Bilayer.lattice_ne_zero w.L d (add_eq_left.mp (show t = r from (congrArg Prod.fst he).symm))
  have hz : field w B (upper r) (upper t) = 0 :=
    outside h (fun x _ => above_left r x) (fun x _ => above_left t x) ha
  unfold Bilayer.layerBond
  rw [Fintype.sum_bool]
  simp only [Bilayer.layerSite,Equiv.coe_fn_mk,Bool.xor_false,Bool.xor_true,planar]
  change field w B (upper r) (upper t) + field w B (lower r) (lower t) = field w B (lower r) (lower t)
  rw [hz,zero_add]

theorem both_sheets (ha : (part w B .z)ᴴ = -part w B .z) :
    w.g * (∑ r, rung w B r) + Bilayer.cost w.L * (∑ e, planar w B e) = 0 := by
  have h : Bilayer.bonds (Bilayer.box w.L w.g) (field w B) = 0 := by
    have he := stationary ha
    rw [Fintype.sum_prod_type] at he
    unfold Bilayer.bonds
    simp only [Bilayer.RP.step_eq]
    exact he
  rw [Bilayer.box_bonds (n:=w.L) (F:=field w B) w.nonneg (fun i j => by unfold field; rw [pair_symm i j])] at h
  have hs : ∑ e, planar w B e =
      (∑ r, Bilayer.layerBond w.L w.g (field w B) r (r+Bilayer.ex w.L)) +
        ∑ r, Bilayer.layerBond w.L w.g (field w B) r (r+Bilayer.ey w.L) := by
    rw [Fintype.sum_prod_type,← sum_add_distrib]
    apply sum_congr rfl
    intro r _
    rw [Fintype.sum_bool,add_comm,← upper_drop ha,← upper_drop ha]
    rfl
  rw [hs]
  exact h

end XY.Square.Layers
