module

public import Bilayer.Isolated.Energy

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Isolated
open Translation Response Bilayer.Order

variable {n L : ℕ} {P : Period} {X : Type} [Fintype X]


def transport {a b : ℕ} (h : a = b) : ZMod a × ZMod a ≃+ ZMod b × ZMod b := by
  subst b
  exact AddEquiv.refl _

theorem transport_cast {a b : ℕ} (h : a = b) (x : Cell) :
    transport h ((x.1 : ZMod a),(x.2 : ZMod a)) = ((x.1 : ZMod b),(x.2 : ZMod b)) := by
  subst b; rfl

def sites (h : side n = L+3) : Site (plane n) ≃ XY.Site L :=
  (planeEquiv n).trans (transport h).toEquiv

def index (n : ℕ) (r : Rung n) : Site (plane n) := (planeEquiv n).symm r

@[simp] theorem pos_index (r : Rung n) : planePos n (index n r) = r :=
  (planeEquiv n).apply_symm_apply r

@[simp] theorem index_pos (i : Site (plane n)) : index n (planePos n i) = i :=
  (planeEquiv n).symm_apply_apply i

@[simp] theorem sites_index (h : side n = L+3) (r : Rung n) :
    sites h (index n r) = transport h r := by
  change transport h (planePos n (index n r)) = _
  rw [pos_index]

theorem sites_project (h : side n = L+3) (r : Cell) :
    sites h (index n (wrap n r)) = XY.project L r := by
  rw [sites_index]
  exact transport_cast h r

theorem sign_project (n : ℕ) (r : Cell) :
    sublatticeSign (index n (wrap n r)).2 = XY.Square.stagger r := by
  rw [← shade_plane,pos_index]
  simpa [layerSite,XY.Square.stagger] using physical_sign n 0 r false

theorem edge_sign {v : Cell} (hv : XY.Square.stagger v = -1) (r : Rung n) :
    sublatticeSign (index n r).2 * sublatticeSign (index n (r + wrap n v)).2 = -1 := by
  obtain ⟨s,rfl⟩ := wrap_onto n r
  rw [← map_add,sign_project,sign_project,XY.Square.stagger_add,hv,← mul_assoc,
    XY.Square.stagger_unit,one_mul]

end Bilayer.Isolated
