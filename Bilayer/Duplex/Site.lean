module

public import Bilayer.Reduction.Motion
public import Bilayer.Reduction.Twins

/-! Use the parity of the second integer to encode the physical layer. The
checkerboard bit used by Pole is obtained only after wrapping the planar site. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 900000

open Dots (Dye flipX wall)

def proj (p : Cell) : Cell := (p.1, p.2 / 2)
def layer (p : Cell) := decide (p.2 % 2 = 1)
def join (x : Cell) (l : Bool) : Cell := (x.1, 2 * x.2 + if l then 1 else 0)

@[simp] theorem project (x : Cell) (l : Bool) : proj (join x l) = x := by
  cases l <;> ext <;> simp [proj,join]; omega

@[simp] theorem select (x : Cell) (l : Bool) : layer (join x l) = l := by
  cases l <;> simp [layer,join]

@[simp] theorem restore (p : Cell) : join (proj p) (layer p) = p := by
  ext <;> simp [join,layer,proj]
  split <;> omega

theorem cases_site (p : Cell) : ∃ x l, p = join x l := ⟨_,_,(restore p).symm⟩

def vertex (n : ℕ) (p : Cell) : Vertex n :=
  let r := Bilayer.wrap n (proj p)
  (r, Bilayer.shade r ^^ layer p)

abbrev point (w : World) := vertex w.L
abbrev ink (w : World) (p : Cell) (a : Dye) := spin (point w p) a
abbrev link (w : World) (p q : Cell) := pair (point w p) (point w q)

def tone (p : Cell) := if layer p then -stagger (proj p) else stagger (proj p)

@[simp] theorem bottom (n : ℕ) (x : Cell) :
    vertex n (join x false) = Layers.vertex n x := by simp [vertex,Layers.vertex]

@[simp] theorem top (n : ℕ) (x : Cell) :
    vertex n (join x true) = switch n (Layers.vertex n x) := by
  simp [vertex,switch,Layers.vertex,Bilayer.RP.flipSite,Bilayer.RP.flipPoint]

theorem paint (w : World) (p : Cell) : color w.L (point w p) = tone p := by
  obtain ⟨x,l,rfl⟩ := cases_site p
  cases l
  · simpa only [point,bottom,tone,select,project,Bool.false_eq_true,ite_false] using
      Layers.paint w x
  simp only [point,vertex,tone,select,project,ite_true,← Layers.paint w x]
  change Bilayer.sublatticeSign (Bilayer.shade _ ^^ true) =
    -Bilayer.sublatticeSign (Bilayer.shade _)
  cases Bilayer.shade (Bilayer.wrap w.L x) <;> norm_num [Bilayer.sublatticeSign]

theorem vertex_separate {x y : Cell} (h : x ≠ y) :
    ∀ᶠ n : ℕ in atTop, vertex n x ≠ vertex n y := by
  by_cases hp : proj x = proj y
  · refine Eventually.of_forall fun n he => h ?_
    have hb : layer x = layer y := by
      have hi := congrArg Prod.snd he
      simp only [vertex,hp] at hi
      cases hx : layer x <;> cases hy : layer y <;>
        cases hz : Bilayer.shade (Bilayer.wrap n (proj y)) <;> simp_all only [Bool.xor_false,
          Bool.xor_true,Bool.not_false,Bool.not_true,Bool.true_eq_false,Bool.false_eq_true]
    exact (restore x).symm.trans ((congrArg₂ join hp hb).trans (restore y))
  filter_upwards [Layers.vertex_separate hp] with n hn he
  have h' : Bilayer.wrap n (proj x) = Bilayer.wrap n (proj y) := congrArg Prod.fst he
  apply hn
  simp only [Layers.vertex,h']

theorem apart {x y : Cell} (h : x ≠ y) : ∀ᶠ w in large, point w x ≠ point w y :=
  (show Tendsto World.L large atTop from tendsto_comap).eventually (vertex_separate h)

def swap (x : Cell) := join (proj x) (!layer x)
def vertical (x : Cell) := join (Dots.flipY (proj x)) (layer x)
def turn (x : Cell) := join (Dots.diag (proj x)) (layer x)
def drift (z x : Cell) := join (z + proj x) (layer x)

@[simp] theorem wall_join (x l) : wall (join x l) = join (wall x) l := rfl
@[simp] theorem flip_join (x l) : flipX (join x l) = join (flipX x) l := rfl
@[simp] theorem swap_join (x l) : swap (join x l) = join x (!l) := by simp [swap]
@[simp] theorem vertical_join (x l) : vertical (join x l) = join (Dots.flipY x) l := by simp [vertical]
@[simp] theorem turn_join (x l) : turn (join x l) = join (Dots.diag x) l := by simp [turn]
@[simp] theorem drift_join (z x l) : drift z (join x l) = join (z+x) l := by simp [drift]

end XY.Square.Layers.Both
