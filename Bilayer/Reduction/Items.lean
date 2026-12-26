module

public import Bilayer.Reduction.Images
public import XXZ.AtlasGram

/-! Two-layer interpretation of the checked arithmetic in XXZ.AtlasGram. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Atlas
open Finset SquareBand.Gram

variable {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}

def weighted (g : Format) (d : ℕ) (m : Dots.Mode) (w : World) (a b : Dots.Atlas.Item) :=
  (Dots.Atlas.scalar g d a b:ℝ) * form m w a.info b.info

theorem swap (hg : g.ready d) {a b : Dots.Atlas.Item} (ha : Dots.Atlas.Valid m a) (hb : Dots.Atlas.Valid m b) (w) :
    weighted g d m w a b = weighted g d m w b a := by
  have he : (Dots.Atlas.scalar g d a b:ℝ) = Dots.Atlas.scalar g d b a := by
    rw [Dots.Atlas.scalar_eq hg,Dots.Atlas.scalar_eq hg]
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [weighted,weighted,he,(proj_law m).swap w ha.1 hb.1]

def rect (g : Format) (d : ℕ) (m : Dots.Mode) (w : World) (u v : Dots.Atlas.Group) :=
  Dots.total u fun a => Dots.total v fun b => weighted g d m w a b

theorem gram_positive (hg : g.ready d) {l : Dots.Atlas.Group} (hl : Dots.Atlas.Legal m l) :
    ∀ᶠ w in large, 0 ≤ rect g d m w l l := by
  let rows := fun i => l.map fun a => (a.info, Dots.Atlas.factor g d a i)
  have h (i) : ∀ᶠ w in large, 0 ≤ Dots.bil (rows i) (rows i) (form m w) := by
    apply (proj_law m).pos
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact (hl a ha).1
  filter_upwards [(eventually_all_finite (range g.rank).finite_toSet).mpr
    (fun i _ => h i)] with w hw
  have hc := sum_nonneg (s:=range g.rank) (f:=fun i => Dots.bil (rows i) (rows i) (form m w)) hw
  simp only [Dots.bil,rows,Dots.total_map,← Dots.Atlas.total_sum] at hc
  simpa only [rect,weighted,Dots.Atlas.scalar_eq hg,sum_mul] using hc

end XY.Square.Layers.Atlas
