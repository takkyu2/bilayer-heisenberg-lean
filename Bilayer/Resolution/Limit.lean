module

public import Bilayer.Resolution.Bound

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Resolution
open Translation Response Bilayer.Order


/-! # Distinct limits and uniform control by window size -/

variable {g : ℝ} {ω : State} {N : ℕ → ℕ} {ψ : ∀ k, Wave (box (N k) g)}
  {F : Finset Cell} {M : ℕ}

theorem along_upper (h : Approaches g N ψ ω) (hM : 0 < M) (hA : M^2 ≤ F.card) :
    ∀ᶠ k in atTop, Q F (box (N k) g) (ψ k) ≤ peak (ψ k) + 5*(1 + g)/M := by
  filter_upwards [eventually_inj h F,h.2.1.eventually (eventually_gt_atTop 0)] with k hi hn
  exact window_upper hn (h.1 k).1 (h.1 k).ground hM hi hA

theorem small_error {ε : ℝ} (he : 0 < ε) (g : ℝ) :
    ∃ M : ℕ, 0 < M ∧ 5*(1+g)/M < ε := by
  have ht : Tendsto (fun M : ℕ => 5*(1+g)/(M:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists

theorem peak_limit (h : Approaches g N ψ ω) :
    Tendsto (fun k => peak (ψ k)) atTop (𝓝 (bragg ω)) := by
  have hw : Bulk g ω := ⟨N,ψ,h⟩
  apply tendsto_order.2
  constructor
  · intro b hb
    obtain ⟨M,hM,hε⟩ := small_error (sub_pos.mpr hb) g
    have hA : M^2 ≤ (Bilayer.square M).card := by rw [square_card]; gcongr; omega
    have hlt : b + 5*(1+g)/M < moment ω (Bilayer.square M) :=
      lt_of_lt_of_le (by linarith) (bragg_le_moment hw (square_nonempty _))
    filter_upwards [along_upper h hM hA,(h.moment_limit _).eventually (lt_mem_nhds hlt)]
      with k hk ht
    exact lt_of_add_lt_add_right (ht.trans_le hk)
  intro b hb
  obtain ⟨_,⟨F,hF,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
    (s:={x | ∃ F : Finset Cell, F.Nonempty ∧ x = moment ω F})
    ⟨_,{0},singleton_nonempty _,rfl⟩ hb
  filter_upwards [(h.moment_limit F).eventually (gt_mem_nhds hlt)] with k hk
  exact (peak_le_window (h.1 k).1 (h.1 k).ground hF).trans_lt hk

theorem window_rate (h : Bulk g ω) (hM : 0 < M) (hA : M^2 ≤ F.card) :
    moment ω F ≤ bragg ω + 5*(1 + g)/M := by
  obtain ⟨N,ψ,h⟩ := h
  exact le_of_tendsto_of_tendsto (h.moment_limit F)
    ((peak_limit h).add tendsto_const_nhds) (along_upper h hM hA)

theorem all_windows (h : Bulk g ω) {D : ℕ → Finset Cell}
    (hd : Tendsto (fun k => (D k).card) atTop atTop) :
    Tendsto (fun k => moment ω (D k)) atTop (𝓝 (bragg ω)) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [hd.eventually (eventually_gt_atTop 0)] with k hk
    exact hb.trans_le (bragg_le_moment h (card_pos.mp hk))
  intro b hb
  obtain ⟨M,hM,hε⟩ := small_error (sub_pos.mpr hb) g
  filter_upwards [hd.eventually (eventually_ge_atTop (M^2))] with k hk
  exact (window_rate h hM hk).trans_lt (by linarith)


end Bilayer.Resolution
