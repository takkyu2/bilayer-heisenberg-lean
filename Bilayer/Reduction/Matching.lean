module

public import Bilayer.Reduction.Pairs
public import XXZ.DotsMatching

/-! Adapt the operator identities in XXZ.DotsMatching to a layer of the bilayer.
All geometry-independent encodings are shared with the single-layer proof. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
open Dots (Dye Stroke Tint Twins wall flipX flipY diag plus Match carry flat flat_perm order order_perm)
open Dots.Dye

variable {w : World} {g : ℝ} {f : Cell → Cell}

variable {A B : Dots.Match}

theorem Motion.carry_ev (h : Motion w f) (A) :
    moment w (Dots.carry f A) = moment w A := by
  obtain ⟨e,g,hg⟩ := h.lift
  have he : MovesOp e (chain w A) (chain w (Dots.carry f A)) := by
    induction A with
    | nil => exact .one _
    | cons a l ih => exact (hg.link_move a.1 a.2).mul ih
  simpa only [moment,hg.fixed] using congrArg Complex.re (he.expectation w.ψ)

theorem link_flip (w : World) (x y) : link w x y = link w y x := by
  have he (a) : ink w x a * ink w y a = ink w y a * ink w x a := by
    by_cases h : point w x = point w y
    · simp [ink,h]
    exact separate h _ _
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (he .x) (he .y)) (he .z)

theorem link_off {a b c d : Cell} (ha : a ≠ c) (hb : a ≠ d) (hc : b ≠ c) (hd : b ≠ d) :
    ∀ᶠ w in large, Commute (link w a b) (link w c d) := by
  filter_upwards [apart ha,apart hb,apart hc,apart hd] with w hw hw' h' h''
  have he (i j : Dots.Dye) : Commute (ink w a i * ink w b i) (ink w c j * ink w d j) :=
    ((separate hw _ _).mul_left (separate h' _ _)).mul_right
      ((separate hw' _ _).mul_left (separate h'' _ _))
  have h (i) : Commute (ink w a i * ink w b i) (link w c d) :=
    ((he i .x).add_right (he i .y)).add_right (he i .z)
  exact ((h .x).add_left (h .y)).add_left (h .z)

theorem chain_perm (hp : A.Perm B) (hn : (Dots.flat A).Nodup) :
    ∀ᶠ w in large, chain w A = chain w B := by
  induction hp with
  | nil => simp
  | cons x hp ih =>
    change (x.1::x.2::Dots.flat _).Nodup at hn
    filter_upwards [ih hn.of_cons.of_cons] with w hw
    simp only [chain,List.map_cons,List.prod_cons] at hw ⊢
    rw [hw]
  | swap x y l =>
    change (y.1::y.2::x.1::x.2::Dots.flat l).Nodup at hn
    simp only [List.nodup_cons,List.mem_cons,not_or] at hn
    filter_upwards [link_off hn.1.2.1 hn.1.2.2.1 hn.2.1.1 hn.2.1.2.1] with w hw
    simp only [chain,List.map_cons,List.prod_cons,← mul_assoc]
    rw [hw.eq]
  | trans h k ih ih' =>
    filter_upwards [ih hn,ih' ((Dots.flat_perm h).nodup_iff.mp hn)] with w hw h'
    exact hw.trans h'

theorem chain_order (w A) : chain w (A.map Dots.order) = chain w A := by
  unfold chain
  rw [List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply,Dots.order]
  split
  · rfl
  exact link_flip ..

theorem perm_moment (hp : (A.map Dots.order).Perm (B.map Dots.order)) (hn : (Dots.flat A).Nodup) :
    ∀ᶠ w in large, moment w A = moment w B := by
  filter_upwards [chain_perm hp ((Dots.order_perm A).nodup_iff.mpr hn)] with w hw
  simp only [chain_order] at hw
  rw [moment,moment,hw]

end XY.Square.Layers
