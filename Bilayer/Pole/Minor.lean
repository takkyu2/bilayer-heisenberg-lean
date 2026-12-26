module

public import Bilayer.Pole.Round

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


def estimate (a b l : Coefficients) (c h v r : ℤ) :=
  fixedRows a b c ++ firstRows h v ++ Lin.diff (rows 3 l) (Lin.mul r Lin.r300)

theorem estimate_le (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (a b : Coefficients) {l : Coefficients} (hl : ∀ z ∈ l, z.1 ∈ reachSet 3)
    (c : ℤ) {h v r : ℤ} {d e : Mode n → ℝ}
    (hp : -8 * (𝔼 p, d p * (4+4*zeta p)) ≤ (h:ℝ))
    (hv : -8 * (𝔼 p, d p * (1+parityM p)) ≤ (v:ℝ))
    (hr : ∑ x ∈ reachSet 3, |(atCell l x:ℝ) - projection e x| ≤ (r:ℝ)) :
    Lin.val u (estimate a b l c h v r) ≤ localPrice u a b c d e := by
  rw [estimate,Lin.val_append,Lin.val_append,localPrice,sub_eq_add_neg,← neg_mul]
  exact add_le_add (add_le_add le_rfl (first_round hn hg hu hp hv)) (third_round hn hg hu hl hr)

variable {ι : Type} [Fintype ι]

theorem integer_bound (hn : 12 < side n) (hg : 0 < g) (hu : Ground (box n g) u)
    {a b l : Coefficients} (hb : ∀ z ∈ b, Close 4 z.1) (hl : ∀ z ∈ l, z.1 ∈ reachSet 3)
    {c h v r : ℤ} {d e : Mode n → ℝ} (he : ∀ p, e (mirrorX p) = e p)
    (hp : -8 * (𝔼 p, d p * (4+4*zeta p)) ≤ (h:ℝ))
    (hv : -8 * (𝔼 p, d p * (1+parityM p)) ≤ (v:ℝ))
    (hr : ∑ x ∈ reachSet 3, |(atCell l x:ℝ) - projection e x| ≤ (r:ℝ))
    {B : Fin 5 → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : Mode n → ℝ} (hd : ∀ p, 0 ≤ D p)
    {α : ℝ} (h₀ : ∀ x, 0 ≤ x → payment (prices a b c d e) B q ν (0,false) x ≤ α)
    (hf : ∀ p, p ≠ (0,false) → ∀ x, 0 < x →
      payment (prices a b c d e) B q ν p x*x ≤ 2*lambda g p*D p) :
    Lin.val u (estimate a b l c h v r) ≤ 96 * ((𝔼 p, D p) + α*peak u) := by
  apply (estimate_le hn hg.le hu a b hl c hp hv hr).trans
  rw [localPrice_eq hn hg.le hu _ _ _ _ _ hb he]
  exact mul_le_mul_of_nonneg_left (normalized (by unfold side at hn; omega) hg hu
    hB hq hν hd h₀ hf) (by norm_num)

end Bilayer.Pole
