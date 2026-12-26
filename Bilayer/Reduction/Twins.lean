module

public import Bilayer.Reduction.Words

/-! Transport the reflected-product argument of XXZ.DotsTwins and
XXZ.DotsWords across a cut through both planes. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso Mirror
open Dots (Dye Twins Stroke wall)
open Bilayer.Pole (Vertex divide)
open Bilayer.RP (Wall bank flipSite flipPoint turn leftArc)
variable {L : ℕ} {w : World}

theorem twins_spin {I : Type} [Fintype I] {d : Cut (Vertex L) I} {k : I}
    (hc : color L (d.r k) = -color L (d.l k)) (a : Dye) :
    Twins d (spin (d.l k) a) (-spin (d.r k) a) := by
  have hx := Twins.bits d k false
  have hy := Twins.bits d k true
  cases a
  · simpa [spin,sx,hc,add_comm] using (hx.add hy).smul (color L (d.l k))
  · have hu := ((hx.sub hy).smul (color L (d.l k))).smul Complex.I
    rw [Bool.not_false,Bool.not_true,← neg_sub (ladder (d.r k) false)] at hu
    simpa only [spin,sy,Bool.not_false,Bool.not_true,hc,Complex.ofReal_neg,neg_smul,
      smul_neg,neg_neg,Complex.conj_ofReal,Complex.conj_I] using hu
  · simpa only [spin,sz,hop,Bool.not_true,Bool.not_false,neg_sub] using
      (hy.mul hx).sub (hx.mul hy)


def mirror (n : ℕ) := divide (n:=n) (.x 0)

theorem pos {A B : Op (Vertex w.L)} (h : Twins (mirror w.L) A B) :
    0 ≤ (ev w.ψ (A*B)).re := by
  obtain ⟨v,hv,_,he⟩ := Bilayer.Pole.positive (.x 0) w.nonneg w.ground
  rw [World.ψ,he]
  exact h.pos hv

theorem reflected (n : ℕ) (x : Cell) :
    flipSite (.x 0) (vertex n x) = vertex n (wall x) := by
  apply Prod.ext
  · change flipPoint (.x 0) (Bilayer.wrap n x) = Bilayer.wrap n (wall x)
    simp [flipPoint,Bilayer.RP.turn,wall,Bilayer.wrap]
  · change (!Bilayer.shade (Bilayer.wrap n x)) = Bilayer.shade (Bilayer.wrap n (wall x))
    rw [Bilayer.shade_wrap,Bilayer.shade_wrap]
    apply Bool.eq_iff_iff.mpr
    simp [wall,Int.odd_iff]
    omega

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

end XY.Square.Layers
