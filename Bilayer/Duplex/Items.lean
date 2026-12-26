module

public import Bilayer.Duplex.Images
public import XXZ.AtlasGram

/-! Items for operators on both layers, adapted from Bilayer.Reduction.Items. -/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both.Atlas
open Finset SquareBand.Gram

variable {l : Bool} {m : Dots.Mode} {g : Format} {n d i j k : ℕ} {w : World} {D : Dots.Index}

def inspect (l : Bool) (m : Dots.Mode) (u : Dots.Atlas.Item) :=
  Dots.validTile u.info &&
  (!m.rp || u.info.2.all (fun x => decide (0 ≤ x.1))) &&
  (u.turns.map (fun x => (Dots.tile x.1,x.2)) == images l m u.info)

def Valid (l : Bool) (m : Dots.Mode) (a : Dots.Atlas.Item) :=
  Dots.Accept m.rp a.info ∧ a.turns.map (fun x => (Dots.tile x.1,x.2)) = images l m a.info

def Legal (l : Bool) (m : Dots.Mode) (u : Dots.Atlas.Group) := ∀ a ∈ u, Valid l m a

theorem checked {a : Dots.Atlas.Item} (h : inspect l m a) : Valid l m a := by
  simp only [inspect,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨⟨Dots.valid_tile h.1.1,fun h' => h.1.2.resolve_left (by simp [h'])⟩,h.2⟩

def weighted (g : Format) (d : ℕ) (l : Bool) (m : Dots.Mode) (w : World) (a b : Dots.Atlas.Item) :=
  (Dots.Atlas.scalar g d a b:ℝ) * form l m w a.info b.info

theorem swap (hg : g.ready d) {a b : Dots.Atlas.Item} (ha : Valid l m a) (hb : Valid l m b) (w) :
    weighted g d l m w a b = weighted g d l m w b a := by
  have he : (Dots.Atlas.scalar g d a b:ℝ) = Dots.Atlas.scalar g d b a := by
    rw [Dots.Atlas.scalar_eq hg,Dots.Atlas.scalar_eq hg]
    exact sum_congr rfl fun _ _ => mul_comm ..
  rw [weighted,weighted,he,(proj_law l m).swap w ha.1 hb.1]

def rect (g : Format) (d : ℕ) (l : Bool) (m : Dots.Mode) (w : World) (u v : Dots.Atlas.Group) :=
  Dots.total u fun a => Dots.total v fun b => weighted g d l m w a b

theorem gram_positive (hg : g.ready d) {u : Dots.Atlas.Group} (hl : Legal l m u) :
    ∀ᶠ w in large, 0 ≤ rect g d l m w u u := by
  let rows := fun i => u.map fun a => (a.info, Dots.Atlas.factor g d a i)
  have h (i) : ∀ᶠ w in large, 0 ≤ Dots.bil (rows i) (rows i) (form l m w) := by
    apply (proj_law l m).pos
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact (hl a ha).1
  filter_upwards [(eventually_all_finite (range g.rank).finite_toSet).mpr
    (fun i _ => h i)] with w hw
  have hc := sum_nonneg (s:=range g.rank) (f:=fun i => Dots.bil (rows i) (rows i) (form l m w)) hw
  simp only [Dots.bil,rows,Dots.total_map,← Dots.Atlas.total_sum] at hc
  simpa only [rect,weighted,Dots.Atlas.scalar_eq hg,sum_mul] using hc

end XY.Square.Layers.Both.Atlas
