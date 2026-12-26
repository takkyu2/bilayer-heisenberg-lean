module

public import Bilayer.Weak.Joint

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Weak
open Translation Response Bilayer.Order Bilayer.Isolated

variable {n : ℕ} {g : ℝ} {P : Period} {v : Wave (plane n)} {u : Wave (box n g)}
  {F : Finset Cell} {a m : ℝ}

attribute [-instance] XY.configFintype

open Bilayer.Resolution

/-! # Quantifier order for small positive couplings -/

theorem transfer (h : Detection) (hF : F.Nonempty) {M : ℕ}
    (hM : 0 < M) (hA : M^2 ≤ F.card) (ha : a < 81/10000) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : ℝ, 0 < g → ∀ ω, Bulk g ω →
      2*a - m*g ≤ 6 * (bragg ω + 5*(1+g)/M + 5/M) := by
  obtain ⟨m,hm,he⟩ := finite_penalty h hF ha
  refine ⟨m,hm,fun g hg ω hw => ?_⟩
  have hc := window_rate hw hM hA
  obtain ⟨N,ψ,hw⟩ := hw
  have ht := hw.moment_limit F
  have ht' := ((ht.add ((fee_zero g).comp hw.2.1)).add_const (5/(M:ℝ))).const_mul 6
  have h₁ : 2*a - m*g ≤ 6 * (moment ω F + 0 + 5/M) := by
    apply ge_of_tendsto ht'
    filter_upwards [hw.2.1.eventually (eventually_ge_atTop m),
      eventually_inj hw F] with k hk hi
    obtain ⟨v,hv⟩ := exists_ground (plane (N k))
    have hu := (hw.1 k).ground
    have h₂ := windows_lower hg.le hu (Nat.cast_nonneg (α:=ℝ) m) hv (he _ hk hi v hv)
    have h₃ := symmetric_upper (hm.trans_le hk) hg hu hM hi hA
    simp only [Function.comp_apply]
    linarith
  linarith


theorem small_positive (h : Detection) {b : ℝ} (hb : b < 27/10000) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ω, Bulk g ω → b ≤ bragg ω := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 3*b < 81/10000 by linarith)
  obtain ⟨M,hM,hε⟩ := small_error (show 0 < a/3 - b by linarith) 2
  have hA : M^2 ≤ (Bilayer.square M).card := by rw [square_card]; gcongr; omega
  obtain ⟨m,hm,he⟩ := transfer h (square_nonempty M) hM hA ha'
  have hmp : 0 < (m:ℝ) := by positivity
  have hr : 0 < 2*a - 6*(b + 5*(1+2)/M) := by linarith
  refine ⟨min 1 ((2*a-6*(b+5*(1+2)/M))/m),by positivity,fun g hg hd ω hw => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd
  have h₃ : 5*(1+g)/M + 5/M ≤ 5*(1+2)/M := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [he g hg ω hw,(le_div_iff₀ hmp).mp h₂]

theorem interval (h : Detection) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 ≤ g → g ≤ δ → ∀ ω, Bulk g ω →
      27/20000 ≤ bragg ω := by
  obtain ⟨δ,hδ,he⟩ := small_positive h (b:=27/20000) (by norm_num)
  refine ⟨δ,hδ,fun g hg hd ω hw => ?_⟩
  rcases hg.eq_or_lt with rfl|hgp
  · exact order_of_detection h hw
  exact he g hgp hd ω hw

end Bilayer.Weak
