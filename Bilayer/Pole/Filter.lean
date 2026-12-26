module

public import Bilayer.Pole.Ledger

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


variable {ι : Type} [Fintype ι]

theorem fromPrices (hg : 0 < g) {ω : State} (hω : Bulk g ω)
    {a b : Coefficients} (hb : ∀ z ∈ b, Close 4 z.1) {c : ℤ}
    {d e : ∀ n, Mode n → ℝ} (he : ∀ n p, e n (mirrorX p) = e n p)
    {B : Fin 5 → List Beam} {q : ι → Beam} {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : ∀ n, Mode n → ℝ} {β α : ℝ} (ha : 0 < α)
    (hc : ∀ᶠ n in atTop,
      (∀ k, allowed n k.val (B k)) ∧ (∀ i, (q i).fits n 0) ∧
      (∀ p, 0 ≤ D n p) ∧
      (∀ x, 0 ≤ x → payment (prices a b c (d n) (e n)) B q ν (0,false) x ≤ α) ∧
      (∀ p, p ≠ (0,false) → ∀ x, 0 < x →
        payment (prices a b c (d n) (e n)) B q ν p x*x ≤ 2*lambda g p*D n p))
    (hs : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      96 * ((𝔼 p, D n p) + α*β) ≤ localPrice u a b c (d n) (e n)) :
    β ≤ bragg ω := by
  apply bulk (w := fun n => prices a b c (d n) (e n)) hg hω hν ha hc
  filter_upwards [eventually_gt_atTop 6,hs] with n hn h
  intro u hu
  have hi := h u hu
  rw [localPrice_eq (by unfold side; omega) hg.le hu _ _ _ _ _ hb (he n)] at hi
  exact le_of_mul_le_mul_left hi (by norm_num)

end Bilayer.Pole
