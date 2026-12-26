module

public import Bilayer.Contact.Project
public import Bilayer.Diagram.Chart

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths Counted Diagram

variable {n : ℕ} {i j : Rung n} {M : Finset (Rung n)}

/-! # Reserving a square at a saturated site

Each of the four links is followed by its counterclockwise turn.
The resulting four corners, four neighbours and centre are distinct
also on the four-by-four torus. -/

abbrev Dir := Bool × Bool

def offset (d : Dir) : Cell :=
  let a : Cell := if d.1 then (0,1) else (1,0)
  if d.2 then a else -a

def turnLeft (d : Dir) : Dir := (!d.1, xor d.1 d.2)

abbrev Seat := Option (Dir × Bool)

def squareOffset : Seat → Cell
  | none => 0
  | some (d,false) => offset d
  | some (d,true) => offset d + offset (turnLeft d)

def squareSite (i : Rung n) (s : Seat) := i + wrap n (squareOffset s)

theorem step_eq (i : Rung n) (d : Dir) : contact i d = i + wrap n (offset d) := by
  rcases d with ⟨a,b⟩
  cases a <;> cases b <;> simp only [contact,offset,lattice,ex,ey,sub_eq_add_neg,
    Bool.false_eq_true,ite_false,ite_true,map_neg]

theorem squareSite_inj (hn : 0 < n) (i : Rung n) : Injective (squareSite i) := by
  have hc : Chart.Fits ⟨4,false⟩ n := ⟨by simp [side]; omega,by simp⟩
  have he : ∀ s t : Seat, ((squareOffset s).1-(squareOffset t).1).natAbs < 4 ∧
      ((squareOffset s).2-(squareOffset t).2).natAbs < 4 ∧
      (squareOffset s = squareOffset t → s = t) := by decide +kernel
  intro s t h
  obtain ⟨hx,hy,h'⟩ := he s t
  exact h' (abs_bound hc hx hy (add_left_cancel h))

theorem square_zero (i : Rung n) : squareSite i none = i := by
  simp [squareSite,squareOffset]

theorem square_link (i : Rung n) (d : Dir) : squareSite i (some (d,false)) ∈ links i := by
  exact mem_image.mpr ⟨d,mem_univ _,step_eq i d⟩

theorem square_turn (i : Rung n) (d : Dir) :
    squareSite i (some (d,true)) ∈ links (squareSite i (some (d,false))) := by
  refine mem_image.mpr ⟨turnLeft d,mem_univ _,?_⟩
  rw [step_eq]
  simp [squareSite,squareOffset,add_assoc]

end Bilayer.Triplet.Cluster.Marker
