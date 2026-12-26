module

public import Bilayer.Pole.Beam
public import Bilayer.Order.Peak

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped BigOperators
open scoped ComplexConjugate Matrix

namespace Bilayer.Pole
open Translation Response Bilayer.Order Bilayer.Dynamic

variable {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {m : ℕ} {ι : Type} [Fintype ι]
set_option maxHeartbeats 500000

theorem total_observed (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u)
    {w : Mode n → Fin m → ℝ} {v : Mode n → ι → ℝ}
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : Mode n → ℝ} (hd : ∀ p, 0 ≤ D p)
    {α : ℝ} (h₀ : ∀ x, 0 ≤ x → stencil (w (0,false)) ν (v (0,false)) x ≤ α)
    (h : ∀ p, p ≠ (0,false) → ∀ x, 0 < x →
      stencil (w p) ν (v p) x*x ≤ 2*lambda g p*D p) :
    ∑ p, observed u p (w p) ν (v p) ≤ (∑ p, D p) + α*(vol (box n g)*peak u) := by
  have hpeak : vol (box n g)*peak u = structureF u (0,false) :=
    mul_div_cancel₀ _ (vol_pos _).ne'
  have hs : ∑ p : Mode n, (if p = (0,false) then α * structureF u p else 0) =
      α * structureF u (0,false) := by simp
  rw [hpeak,← hs,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p = (0,false)
  · subst p
    rw [ite_eq_left rfl]
    exact (observe_at_origin hn hg.le hu _ _ _ hν h₀).trans (le_add_of_nonneg_left (hd _))
  rw [ite_eq_right hp,add_zero]
  have hl := lambda_pos hg p hp
  have hv := observe hn hg.le hu p (w p)
    (v p) hν (A := 2*lambda g p*D p) (mul_nonneg (by positivity) (hd p)) hl (h p hp)
  rwa [mul_comm (2*lambda g p),mul_div_cancel_right₀ _ (by positivity)] at hv

/-- Integrated comparison with a finite number of reflected moment and
resolvent terms. Away from the origin the budget D is in physical spin units. -/
theorem peak_bound (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u)
    {w : Mode n → Fin m → ℝ} {B : Fin m → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : Mode n → ℝ} (hd : ∀ p, 0 ≤ D p)
    {α : ℝ} (h₀ : ∀ x, 0 ≤ x → payment w B q ν (0,false) x ≤ α)
    (h : ∀ p, p ≠ (0,false) → ∀ x, 0 < x →
      payment w B q ν p x*x ≤ 2*lambda g p*D p) :
    reported u w ≤ (∑ p, D p) + α*(vol (box n g)*peak u) := by
  exact (cancellation hg.le hu w hB hq hν).trans (total_observed hn hg hu hν hd h₀ h)

theorem normalized (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u)
    {w : Mode n → Fin m → ℝ} {B : Fin m → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : Mode n → ℝ} (hd : ∀ p, 0 ≤ D p)
    {α : ℝ} (h₀ : ∀ x, 0 ≤ x → payment w B q ν (0,false) x ≤ α)
    (h : ∀ p, p ≠ (0,false) → ∀ x, 0 < x →
      payment w B q ν p x*x ≤ 2*lambda g p*D p) :
    (𝔼 p, ∑ k, w p k * spectrum u p k.val) ≤ (𝔼 p, D p) + α*peak u := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ]
  change reported u w / vol (box n g) ≤ (∑ p, D p) / vol (box n g) + _
  rw [div_le_iff₀ (vol_pos _),add_mul,div_mul_cancel₀ _ (vol_pos _).ne',
    mul_assoc α, mul_comm (peak u)]
  exact peak_bound hn hg hu hB hq hν hd h₀ h

/-- Transfer the same coefficient estimates to each bulk accumulation
point. No continuity of the ground state in the coupling is used. -/
theorem bulk (hg : 0 < g) {ω : State} (hω : Bulk g ω)
    {w : ∀ n, Mode n → Fin m → ℝ} {B : Fin m → List Beam}
    {q : ι → Beam} {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : ∀ n, Mode n → ℝ} {b α : ℝ} (ha : 0 < α)
    (hc : ∀ᶠ n in atTop,
      (∀ k, allowed n k.val (B k)) ∧ (∀ i, (q i).fits n 0) ∧
      (∀ p, 0 ≤ D n p) ∧
      (∀ x, 0 ≤ x → payment (w n) B q ν (0,false) x ≤ α) ∧
      (∀ p, p ≠ (0,false) → ∀ x, 0 < x →
        payment (w n) B q ν p x*x ≤ 2*lambda g p*D n p))
    (hs : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      (𝔼 p, D n p) + α*b ≤ (𝔼 p, ∑ k, w n p k * spectrum u p k.val)) :
    b ≤ bragg ω := by
  apply bragg_of_peak hω
  filter_upwards [eventually_gt_atTop 0,hc,hs] with n hn h h'
  intro u hu
  obtain ⟨hB,hq,hd,h₀,hp⟩ := h
  have hv := (h' u hu).trans (normalized hn hg hu hB hq hν hd h₀ hp)
  exact le_of_mul_le_mul_left ((add_le_add_iff_left _).mp hv) ha

end Bilayer.Pole
