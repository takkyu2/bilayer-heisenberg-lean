module

public import Bilayer.Weak.Low
public import Bilayer.Weak.High

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated Bilayer.Resolution


/-! # The right limit doubles the zero-coupling Bragg atom

The two states can be selected independently. No continuation of vectors
or of infinite-volume ground states is assumed.
-/

theorem right_uniform {ω : State} (h : Bulk 0 ω) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ξ, Bulk g ξ →
      |bragg ξ - 2*bragg ω| < ε := by
  obtain ⟨d,hd,h₁⟩ := lower_near h (b:=2*bragg ω-ε/2) (by linarith)
  obtain ⟨e,hh,h₂⟩ := upper_near h (b:=2*bragg ω+ε/2) (by linarith)
  refine ⟨min d e,lt_min hd hh,fun g hg ht ξ hw => abs_lt.mpr ?_⟩
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp ht
  constructor <;> linarith [h₁ g hg h₃ ξ hw,h₂ g hg.le h₄ ξ hw]

theorem right_limit {ω : State} (h : Bulk 0 ω) {ξ : ℝ → State}
    (hs : ∀ g : ℝ, 0 < g → Bulk g (ξ g)) :
    Tendsto (fun g => bragg (ξ g)) (𝓝[>] 0) (𝓝 (2*bragg ω)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd,h₁⟩ := right_uniform h he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hd)] with g hg h'
  rw [Real.dist_eq]
  exact h₁ g hg (le_of_lt h') _ (hs _ hg)

end Bilayer.Weak
