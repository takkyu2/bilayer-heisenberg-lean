module

public import Bilayer.SpinGap

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer
open Translation Ward

/-! # Consequences of the two quantitative inequalities -/

variable {g J δ a b : ℝ} {ω : State} {n : ℕ}

theorem finite_level_gap (hg : 0 ≤ g) {u : Wave (box n g)} (hu : Ground (box n g) u) :
    RayleighGap (box n g) u (E₁ 1 g n - E₀ 1 g n) := by
  intro v ho
  rcases (mass_nonneg v).eq_or_lt with hm | hm
  · simp [mass_zero hm.symm,mass]
  let c : ℂ := ↑(Real.sqrt (mass v))⁻¹
  have hc : ‖c‖ ^ 2 = (mass v)⁻¹ := by
    simp [c, sq_abs, Real.sq_sqrt hm.le, inv_pow]
  have hm' : mass (c • v) = 1 := by rw [mass_scale, hc, inv_mul_cancel₀ hm.ne']
  obtain ⟨_,_,_,_,hl⟩ := E₁_attained hg 1 hu
  have h₁ := sub_le_sub_right (hl _ hm' (by rw [pairing_scale,ho,mul_zero])) (E₀ 1 g n)
  rw [level_diff zero_lt_one hu _ hm', one_mul, excitation_residue, residue_scale, hc] at h₁
  rw [excitation_residue]
  calc
    _ ≤ (mass v)⁻¹ * residue (energy (box n g) u) v v / 2 * mass v :=
      mul_le_mul_of_nonneg_right h₁ hm.le
    _ = _ := by field_simp

theorem levels_scale (hg : 0 ≤ g) (hJ : 0 < J) (n : ℕ) :
    E₁ J g n - E₀ J g n = J * (E₁ 1 g n - E₀ 1 g n) := by
  obtain ⟨u,hu⟩ := exists_ground (box n g)
  obtain ⟨v,hv,ho,he,h⟩ := E₁_attained hg J hu
  obtain ⟨w,hw,ho',he',h'⟩ := E₁_attained hg 1 hu
  have hv' := h' _ hv ho
  have hw' := h _ hw ho'
  rw [E₀_eq hJ hu, E₀_eq zero_lt_one hu, he, he']
  rw [he'] at hv'
  rw [he] at hw'
  simp only [physical, one_mul] at *
  have heq := le_antisymm hw' (mul_le_mul_of_nonneg_left hv' hJ.le)
  rw [heq, ← mul_sub]

/-- Order in just one limit point forces collapse of the actual gap along
its approximating sequence. We never take the torus magnetization limit. -/
theorem Approaches.gapless {N : ℕ → ℕ} {u : ∀ k, Wave (box (N k) g)}
    (h : Approaches g N u ω) (hb : 0 < bragg ω) (hJ : 0 < J) :
    Tendsto (fun k => E₁ J g (N k) - E₀ J g (N k)) atTop (𝓝 0) := by
  have hg := (h.1 0).1
  have hω : Bulk g ω := ⟨N,u,h⟩
  simp_rw [levels_scale hg hJ]
  suffices Tendsto (fun k => E₁ 1 g (N k) - E₀ 1 g (N k)) atTop (𝓝 0) by
    simpa using this.const_mul J
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
    ha.trans (sub_pos.mpr (levels_strict hg zero_lt_one _)), ?_⟩
  intro ε hε
  have hi := (square_card_tendsto.const_mul_atTop (show (0:ℝ) < 4 by norm_num)).const_div_atTop
      (g+4)
  obtain ⟨m,hm⟩ := (hi.eventually (gt_mem_nhds (mul_pos hε hb))).exists
  have hm' := hm.trans_le (mul_le_mul_of_nonneg_left
    (bragg_le_moment hω (square_nonempty m)) hε.le)
  filter_upwards [h.large (2*m), ((h.moment_limit (square m)).const_mul ε).eventually
    (lt_mem_nhds hm')] with k hk hl
  have hQ := Q_estimate hg (h.1 k).ground (finite_level_gap hg (h.1 k).ground)
    (square_nonempty m) (square_injective m hk)
  by_contra! hh
  have hnn : 0 ≤ Q (square m) (box (N k) g) (u k) := by unfold Q; positivity
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hh hnn).trans hQ)) hl

theorem exists_boundary_of_mem (hab : a ≤ b) (ha : a ∈ ordered) (hb : b ∉ ordered) :
    ∃ g ∈ Set.Icc a b, g ∈ frontier ordered := by
  by_contra h
  push Not at h
  have hc : Set.Icc a b ⊆ interior ordered ∪ (closure ordered)ᶜ := by
    intro x hx
    exact or_iff_not_imp_left.mpr fun h₁ h₂ => h x hx ⟨h₂,h₁⟩
  have h₁ : (Set.Icc a b ∩ interior ordered).Nonempty :=
    ⟨a, Set.left_mem_Icc.mpr hab,
      (hc (Set.left_mem_Icc.mpr hab)).resolve_right (fun h' => h' (subset_closure ha))⟩
  have h₂ : (Set.Icc a b ∩ (closure ordered)ᶜ).Nonempty :=
    ⟨b, Set.right_mem_Icc.mpr hab,
      (hc (Set.right_mem_Icc.mpr hab)).resolve_left (fun h' => hb (interior_subset h'))⟩
  obtain ⟨x,_,hi,hc'⟩ := isPreconnected_Icc _ _ isOpen_interior
    isClosed_closure.isOpen_compl hc h₁ h₂
  exact hc' (subset_closure (interior_subset hi))

theorem boundary_between (hab : a ≤ b) (ha : a ∈ ordered) (h : UniformGap b δ)
    (hd : 0 < δ) : ∃ g ∈ Set.Icc a b, g ∈ frontier ordered :=
  exists_boundary_of_mem hab ha (fun hb => ordered_gapless hb hd h)

theorem target_existence : Target.Existence :=
  fun _ hg => ⟨exists_selected hg, exists_bulk hg, fun _ hω _ => bragg_tendsto hω⟩

theorem threshold_gap (hg : 47/10 ≤ g) : 1/200 ≤ g - 939/200 := by linarith

theorem strong_of_gap (h : ∀ g : ℝ, 47/10 ≤ g → UniformGap g (g-939/200)) :
    Target.Strong := by
  intro g hg
  have hp : 0 ≤ g := by linarith
  have hd : 0 < g-939/200 := lt_of_lt_of_le (by norm_num) (threshold_gap hg)
  have h' := h g hg
  exact ⟨fun _ _ _ => box_unique hp, h', fun _ hJ => h'.levels hp hJ,
    fun _ hω => ⟨h'.bragg_zero hd hω, fun _ => h'.optical_zero hd hω _⟩⟩

theorem boundary_of_phases (h₁ : Target.Order) (h₂ : Target.Strong) : Target.Boundary := by
  refine exists_boundary_of_mem (by norm_num) ⟨by norm_num, ?_⟩ ?_
  · exact fun ω hω => lt_of_lt_of_le (by norm_num) (h₁ _ (by norm_num) le_rfl ω hω).1
  · intro ho
    obtain ⟨ω,hω⟩ := exists_bulk ho.1
    exact (ho.2 _ hω).ne ((h₂ _ le_rfl).2.2.2 _ hω).1.symm

end Bilayer
