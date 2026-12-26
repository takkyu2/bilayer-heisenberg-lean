module

public import Bilayer.Weak.Match

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated Bilayer.Resolution


variable {n : ℕ} {g r : ℝ} {P : Period} {v : Wave (plane n)} {u : Wave (box n g)}
  {F : Finset Cell} {a m : ℝ} {ω : State}
attribute [-instance] XY.configFintype

theorem from_above (h : Bulk 0 ω) (L : ℕ) (ha : 6*bragg ω + 6/((L:ℝ)+3) < a) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : ℝ, 0 ≤ g → ∀ ξ, Bulk g ξ →
      6 * bragg ξ ≤ 2*a + m*g := by
  let F := XY.Square.square L
  have hF : F.Nonempty := Finset.univ_nonempty.map
  obtain ⟨m,hm,he⟩ := signed_finite (r:=-1) (F:=F) (a:=-a) (fun _ hw => by
    unfold F
    linarith only [actual_ceiling h hw L,ha])
  refine ⟨m,hm,fun g hg ξ hw => ?_⟩
  refine (mul_le_mul_of_nonneg_left (bragg_le_moment hw hF) (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  obtain ⟨N,ψ,hw⟩ := hw
  apply le_of_tendsto ((hw.moment_limit F).const_mul 6)
  filter_upwards [hw.2.1.eventually (eventually_ge_atTop m),eventually_inj hw F] with k hk hi
  obtain ⟨v,hv⟩ := exists_ground (plane (N k))
  have h₀ : 0 ≤ symmetric F (ψ k) := by unfold symmetric; positivity
  have h₁ := signed_windows hg (hw.1 k).ground (Nat.cast_nonneg (α:=ℝ) m)
    hv (he _ hk hi v hv)
  linarith

theorem upper_near (h : Bulk 0 ω) {b : ℝ} (hb : 2 * bragg ω < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ δ → ∀ ξ, Bulk g ξ → bragg ξ ≤ b := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 6*bragg ω < 3*b by linarith)
  have ht : Tendsto (fun L : ℕ => 6 / ((L:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)) tendsto_natCast_atTop_atTop)
  obtain ⟨L,hL⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr ha))).exists
  obtain ⟨m,hm,he⟩ := from_above (a:=a) h L (by linarith)
  have hmp : 0 < (m:ℝ) := by positivity
  have hr : 0 < 6*b - 2*a := by linarith
  refine ⟨(6*b - 2*a)/m,by positivity,fun g hg hd ξ hw => ?_⟩
  linarith [he g hg ξ hw,(le_div_iff₀ hmp).mp hd]

end Bilayer.Weak
