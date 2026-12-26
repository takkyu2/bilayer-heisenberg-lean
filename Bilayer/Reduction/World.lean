module

public import Bilayer.Reduction.Spins

/-! Restrict local tests to layer zero.  The state is always the actual
two-layer ground state at its coupling. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Dots (Dye)
open Bilayer.Pole (Vertex)

structure World where
  L : ℕ
  g : ℝ
  u : Bilayer.Wave (Bilayer.box L g)
  nonneg : 0 ≤ g
  ground : Bilayer.Ground (Bilayer.box L g) u

theorem realized (L : ℕ) {g : ℝ} (hg : 0 ≤ g) :
    ∃ w : World, w.L = L ∧ w.g = g := by
  obtain ⟨u,h⟩ := Bilayer.exists_ground (Bilayer.box L g)
  exact ⟨⟨L,g,u,hg,h⟩,rfl,rfl⟩

def World.ψ (w : World) := Bilayer.Pole.changeBasis w.g w.u

theorem World.normal (w : World) : XY.mass w.ψ = 1 :=
  (Bilayer.Pole.norm_eq _).trans w.ground.1

def large : Filter World := comap World.L atTop

theorem from_boxes {p : World → Prop} (hp : ∀ᶠ w in large, p w) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℝ, ∀ u : Bilayer.Wave (Bilayer.box n g),
      ∀ (hg : 0 ≤ g) (hu : Bilayer.Ground (Bilayer.box n g) u), p ⟨n,g,u,hg,hu⟩ := by
  obtain ⟨s,hs,h⟩ := hp
  filter_upwards [hs] with n hn g u hg hu
  exact h (show (World.mk n g u hg hu).L ∈ s from hn)

def vertex (n : ℕ) (x : Cell) : Vertex n :=
  (Bilayer.wrap n x,Bilayer.shade (Bilayer.wrap n x))

variable (w : World)

abbrev point (x : Cell) := vertex w.L x
abbrev ink (x : Cell) (a : Dye) := spin (point w x) a
abbrev link (x y : Cell) := pair (point w x) (point w y)

theorem paint (x : Cell) : color w.L (point w x) = stagger x := by
  have h := Bilayer.physical_sign w.L w.g x false
  change Bilayer.sublatticeSign (Bilayer.shade (Bilayer.wrap w.L x) ^^ false) = _ at h
  simpa only [Bool.xor_false,Bool.false_eq_true,ite_false,add_zero,stagger,color,point,vertex] using h

theorem vertex_separate {x y : Cell} (h : x ≠ y) :
    ∀ᶠ n : ℕ in atTop, vertex n x ≠ vertex n y := by
  let k := (x-y).1.natAbs + (x-y).2.natAbs
  filter_upwards [eventually_ge_atTop k] with n hn e
  have hh : Bilayer.wrap n x = Bilayer.wrap n y := congrArg Prod.fst e
  apply h
  apply sub_eq_zero.mp
  apply Bilayer.box_large (n:=n) (k:=k) 0 (by unfold Bilayer.side; omega)
  · simpa only [Int.natCast_natAbs] using
      (Int.ofNat_le.mpr (Nat.le_add_right (x-y).1.natAbs (x-y).2.natAbs))
  · simpa only [Int.natCast_natAbs] using
      (Int.ofNat_le.mpr (Nat.le_add_left (x-y).2.natAbs (x-y).1.natAbs))
  change Bilayer.wrap n (x-y) = 0
  rw [map_sub,hh,sub_self]

theorem apart {x y : Cell} (h : x ≠ y) : ∀ᶠ w in large, point w x ≠ point w y :=
  (show Tendsto World.L large atTop from tendsto_comap).eventually (vertex_separate h)

end XY.Square.Layers
