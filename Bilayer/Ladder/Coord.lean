module

public import Bilayer.Ladder.Index
public import Bilayer.Bonds

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Ladder
open SquareBand SquareBand.Bath SquareBand.Reflection SquareBand.Film Finset Matrix
open scoped Kronecker

variable {n m k : ℕ}


abbrev ArraySite (m : ℕ) := Fin m × Fin (2*m)

def coords (n : ℕ) : Rung n ≃ Fin (side n) × Fin (side n) :=
  ((ZMod.finEquiv (side n)).symm.toEquiv).prodCongr ((ZMod.finEquiv (side n)).symm.toEquiv)

def place (n : ℕ) (g : ℝ) : Site (box n g) ≃ ArraySite (side n) :=
  (layerSite n g).symm |>.trans ((coords n).prodCongr (Equiv.refl Bool)) |>.trans
    (Equiv.prodAssoc _ _ _) |>.trans ((Equiv.refl _).prodCongr (splitSlot _))

theorem place_layer (g : ℝ) (r : Rung n) (b : Bool) :
    place n g (layerSite n g (r,b)) = ((coords n r).1,slot (coords n r).2 b) := by
  simp only [place,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem shift_x (r : Rung n) :
    coords n (r+ex n) = (Film.next (coords n r).1,(coords n r).2) := by
  change ((ZMod.finEquiv (side n)).symm (r.1+(ex n).1),
    (ZMod.finEquiv (side n)).symm (r.2+(ex n).2)) = _
  simp only [ex,wrap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_one,Int.cast_zero,add_zero,
    map_add,map_one]
  rfl

theorem shift_y (r : Rung n) :
    coords n (r+ey n) = ((coords n r).1,Film.next (coords n r).2) := by
  change ((ZMod.finEquiv (side n)).symm (r.1+(ey n).1),
    (ZMod.finEquiv (side n)).symm (r.2+(ey n).2)) = _
  simp only [ey,wrap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_one,Int.cast_zero,add_zero,
    map_add,map_one]
  rfl

end Bilayer.Ladder
