module

public import XXZ.FilmBox

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace XY.Square.Bath
open Finset Matrix Mirror


/-! The half-turn of XXZ.BathRotate works on each edge of any bipartition. -/

theorem rotate_links {X : Type} [Fintype X] (F : Finset X) (B : Frame) {t K : ℝ}
    (hu : B.u = 2*t) (hv : B.v = 2*t) (hw : B.w = K) (ψ : Wave X) :
    ∃ φ : Wave X, mass φ = mass ψ ∧
      ∀ i j, (i ∈ F ↔ j ∉ F) → -4 * Mirror.bare t K φ i j = base B ψ i j := by
  obtain ⟨U,hg,ha,hb,hc⟩ := RotorBox.half_turn F
  refine ⟨U *ᵥ ψ,act_norm hg _,?_⟩
  intro i j hh
  have hij : i ≠ j := by
    rintro rfl
    tauto
  rw [bare_bond _ _ _ hij]
  by_cases hm : i ∈ F
  · simp only [base,hu,hv,hw,obs,at_Z,show ∀ j : X, Probe.x.atSite j = pauliX j from fun _ => rfl,
      show ∀ j : X, Probe.y.atSite j = skewY j from fun _ => rfl,RotorBox.ev_gate,hg.act_mul,
      ha,hb,hc,hm,hh.mp hm,ite_false,ite_true,neg_mul,ev_neg,Complex.neg_re]
    ring
  have hn : j ∈ F := by tauto
  simp only [base,hu,hv,hw,obs,at_Z,show ∀ j : X, Probe.x.atSite j = pauliX j from fun _ => rfl,
    show ∀ j : X, Probe.y.atSite j = skewY j from fun _ => rfl,RotorBox.ev_gate,hg.act_mul,
    ha,hb,hc,hm,hn,ite_false,ite_true,mul_neg,ev_neg,Complex.neg_re]
  ring

end XY.Square.Bath
