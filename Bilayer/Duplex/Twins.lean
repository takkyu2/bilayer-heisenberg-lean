module

public import Bilayer.Duplex.Words

/-! Twins for operators on both layers, adapted from Bilayer.Reduction.Twins. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso Mirror
open Dots (Dye Twins Stroke wall)
open Bilayer.Pole (Vertex divide)
open Bilayer.RP (Wall bank flipSite flipPoint turn leftArc)
variable {L : ℕ} {w : World}

theorem reflected (n : ℕ) (x : Cell) :
    flipSite (.x 0) (vertex n x) = vertex n (wall x) := by
  obtain ⟨p,l,rfl⟩ := cases_site x
  cases l
  · simpa only [wall_join,bottom] using Layers.reflected n p
  rw [wall_join,top,top,← Layers.reflected]
  rfl

theorem left_ink (x : Cell) (h : 0 ≤ x.1) (a) :
    ∀ᶠ w in large, Twins (mirror w.L) (ink w x a) (-ink w (wall x) a) := by
  have hx : ∀ᶠ w in large, x.1.toNat ≤ w.L :=
    (show Tendsto World.L large atTop from tendsto_comap).eventually (eventually_ge_atTop _)
  filter_upwards [hx] with w hw
  have hl : bank (.x 0) (point w x) = true := by
    change leftArc 0 ((x.1 : Bilayer.Coord w.L)) = true
    rw [leftArc,sub_zero,← Int.toNat_of_nonneg h,Int.cast_natCast,
      ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold Bilayer.side; omega)]
    exact decide_eq_true hw
  unfold ink point
  rw [← reflected]
  refine twins_spin (d:=mirror w.L) (k:=⟨vertex w.L x,hl⟩) ?_ a
  change Bilayer.sublatticeSign (!(vertex w.L x).2) = -Bilayer.sublatticeSign (vertex w.L x).2
  cases (vertex w.L x).2 <;> norm_num [Bilayer.sublatticeSign]

theorem twin_run (u : Stroke Cell) (h : ∀ x ∈ u, 0 ≤ x.1.1) :
    ∀ᶠ w in large, Twins (mirror w.L) (run w u)
      (((-1:ℂ)^u.length) • run w (u.map fun t => (wall t.1,t.2))) := by
  induction u with
  | nil => simpa [run] using (Eventually.of_forall (f:=large)
      (fun w => Twins.one (mirror w.L)))
  | cons k l ih =>
    filter_upwards [left_ink _ (h k List.mem_cons_self) k.2,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))] with w hw h'
    simpa only [run,List.map_cons,List.length_cons,pow_succ,Matrix.mul_smul,
      neg_mul,mul_neg_one,neg_smul,smul_neg] using hw.mul h'

end XY.Square.Layers.Both
