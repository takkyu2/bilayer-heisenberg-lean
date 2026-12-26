module

public import XXZ.FilmBox

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace XY.Square.Bath
open Finset Matrix Mirror


/-! The sublattice gauge of XXZ.BathRotate, keeping the one-site
    longitudinal magnetisations as well as the exchange energy. -/

variable {L : ℕ} {t K : ℝ}

theorem gauge_local (h : Even (L+3)) (B : Frame) (hu : B.u = 2*t) (hv : B.v = 2*t) (hw : B.w = K)
    (ψ : Wave (Site L)) :
    ∃ φ : Wave (Site L), mass φ = mass ψ ∧ -4 * Mirror.total (bare t K) φ = raw B ψ ∧
      ∀ i, (ev φ (pauliZ i)).re ^ 2 = (ev ψ (pauliZ i)).re ^ 2 := by
  have ho := even_iff_two_dvd.mp h
  let F := univ.filter fun i : Site L => shade ho i = 0
  obtain ⟨U,hg,ha,hb,hc⟩ := RotorBox.half_turn F
  refine ⟨U *ᵥ ψ,act_norm hg _,?_,?_⟩
  case refine_2 =>
    intro i
    rw [RotorBox.ev_gate,hc]
    split <;> simp [ev_neg]
  simp only [Mirror.total,raw,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  let e : Edge L := (i,b)
  have hh : e.1 ∈ F ↔ tip e ∉ F := by
    simp only [F,mem_filter,mem_univ,true_and,shade_tip]
    exact (show ∀ j : ZMod 2, j = 0 ↔ ¬j+1=0 by decide) _
  rw [bare_bond _ _ _ (neighbor_ne L i b)]
  change 2*t * obs _ .x .x e.1 (tip e) - 2*t * obs _ .y .y e.1 (tip e) -
    K * obs _ Z Z e.1 (tip e) = base B ψ e.1 (tip e)
  by_cases hm : e.1 ∈ F
  · simp only [base,hu,hv,hw,obs,at_Z,show ∀ j : Site L, Probe.x.atSite j = pauliX j from fun _ => rfl,
      show ∀ j : Site L, Probe.y.atSite j = skewY j from fun _ => rfl,RotorBox.ev_gate,hg.act_mul,
      ha,hb,hc,hm,hh.mp hm,ite_false,ite_true,neg_mul,ev_neg,Complex.neg_re]
    ring
  have hn : tip e ∈ F := by tauto
  simp only [base,hu,hv,hw,obs,at_Z,show ∀ j : Site L, Probe.x.atSite j = pauliX j from fun _ => rfl,
    show ∀ j : Site L, Probe.y.atSite j = skewY j from fun _ => rfl,RotorBox.ev_gate,hg.act_mul,
    ha,hb,hc,hm,hn,ite_false,ite_true,mul_neg,ev_neg,Complex.neg_re]
  ring

end XY.Square.Bath
