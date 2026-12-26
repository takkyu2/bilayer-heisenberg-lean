module

public import Bilayer.Stamp.Dot

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stamp
open Function Diagram Diagram.Compact Diagram.Weighted Diagram.Overlap Marker


variable {R : Type} [Fintype R] [DecidableEq R]
variable {n j m : ℕ} {s : Weighted.Units} {c : Chart} {z g t : ℝ}
variable {V W : Plan} {T U : Rows}

theorem add_iso {x y : Poly R} (hx : Isotropic x) (hy : Isotropic y) : Isotropic (x+y) :=
  ⟨by rw [map_add,hx.1,hy.1],fun a => by rw [map_add,hx.2 a,hy.2 a]⟩

theorem smul_iso {x : Poly R} (hx : Isotropic x) (r : ℂ) : Isotropic (r • x) :=
  ⟨by rw [map_smul,hx.1],fun a => by rw [map_smul,hx.2 a]⟩

theorem isotropic_zero : Isotropic (0 : Poly R) := ⟨map_zero _,fun _ => map_zero _⟩

theorem amount_iso (hz : 0 < z) (α : Cell → R) (T : Rows) :
    Isotropic (amountAt α z T) := by
  induction T with
  | nil => exact isotropic_zero
  | cons e T ih => exact add_iso (smul_iso (weave_iso hz α (Compact.decode e.2)) _) ih

theorem read_iso (hz : 0 < z) (α : Cell → R) (t : ℝ) (V : Plan) :
    Isotropic (readAt α z t V) := by
  induction V with
  | nil => exact isotropic_zero
  | cons a V ih => exact add_iso (smul_iso (amount_iso hz α a.rows) _) ih
end Bilayer.Triplet.Cluster.Stamp
