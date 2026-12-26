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

theorem from_below (h : Bulk 0 ω) (hF : F.Nonempty) {M : ℕ}
    (hM : 0 < M) (hA : M^2 ≤ F.card) (ha : a < 6 * bragg ω) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : ℝ, 0 < g → ∀ ω, Bulk g ω →
      2*a - m*g ≤ 6 * (bragg ω + 5*(1+g)/M + 5/M) := by
  obtain ⟨m,hm,he⟩ := signed_finite (r:=1) (F:=F) (a:=a)
    (fun _ hm => by rw [one_mul]; exact ha.trans_le (actual_floor h hm hF))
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
    have h₂ := signed_windows (r:=1) hg.le hu (Nat.cast_nonneg (α:=ℝ) m) hv (he _ hk hi v hv)
    have h₃ := symmetric_upper (hm.trans_le hk) hg hu hM hi hA
    simp only [Function.comp_apply]
    linarith
  linarith


theorem lower_near (h : Bulk 0 ω) {b : ℝ} (hb : b < 2 * bragg ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : ℝ, 0 < g → g ≤ δ → ∀ ω, Bulk g ω → b ≤ bragg ω := by
  obtain ⟨a,ha,ha'⟩ := exists_between (show 3*b < 6 * bragg ω by linarith)
  obtain ⟨M,hM,hε⟩ := small_error (show 0 < a/3 - b by linarith) 2
  have hA : M^2 ≤ (Bilayer.square M).card := by rw [square_card]; gcongr; omega
  obtain ⟨m,hm,he⟩ := from_below h (square_nonempty M) hM hA ha'
  have hmp : 0 < (m:ℝ) := by positivity
  have hr : 0 < 2*a - 6*(b + 5*(1+2)/M) := by linarith
  refine ⟨min 1 ((2*a-6*(b+5*(1+2)/M))/m),by positivity,fun g hg hd ω hw => ?_⟩
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hd
  have h₃ : 5*(1+g)/M + 5/M ≤ 5*(1+2)/M := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith [he g hg ω hw,(le_div_iff₀ hmp).mp h₂]


end Bilayer.Weak
