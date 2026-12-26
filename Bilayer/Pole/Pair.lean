module

public import Bilayer.Pole.Minor

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000

variable {m : ℕ} {ι : Type} [Fintype ι]

theorem pair_sum (a b : Mode n → ℝ) (hb : ∀ p, b (flipM p) = b p) :
    ∑ p, a p * b p = ∑ p, bothDirections a p * b p := by
  have h := Equiv.sum_comp flip_inv.toPerm (fun p => a p * b p)
  simp only [Function.Involutive.coe_toPerm,hb] at h
  simp only [bothDirections,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,h]
  ring

theorem pair_correction (D : ℕ) (B : List Beam) (u : Wave (box n g)) :
    ∑ p, correction D B p * spectrum u p D =
      ∑ p, bothDirections (correction D B) p * spectrum u p D := by
  apply pair_sum (b := fun p => spectrum u p D)
  intro p
  rw [Dynamic.spectrum,Dynamic.spectrum,flip_inv p,add_comm]

theorem pair_resolvent (q : Beam) (ν : ℝ) (u : Wave (box n g)) :
    ∑ p, q.weight p * resolvent u p ν =
      ∑ p, bothDirections q.weight p * resolvent u p ν := by
  apply pair_sum (b := fun p => resolvent u p ν)
  intro p
  rw [resolvent,resolvent,bothDirections,bothDirections,flip_inv p,add_comm]

def pairedWeights (w : Mode n → Fin m → ℝ) (B : Fin m → List Beam) (p : Mode n) (k : Fin m) :=
  w p k + bothDirections (correction k.val (B k)) p

def symmetricPrice (w : Mode n → Fin m → ℝ) (B : Fin m → List Beam)
    (q : ι → Beam) (ν : ι → ℝ) (p : Mode n) :=
  stencil (pairedWeights w B p) ν (fun i => bothDirections (q i).weight p)

theorem symmetrize (hg : 0 ≤ g) (hu : Ground (box n g) u) (w : Mode n → Fin m → ℝ)
    {B : Fin m → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i) :
    reported u w ≤ ∑ p,
      observed u p (pairedWeights w B p) ν (fun i => bothDirections (q i).weight p) := by
  simp only [reported,observed,pairedWeights,add_mul,sum_add_distrib]
  refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right ?_)
  · rw [sum_comm]
    exact sum_nonneg fun k _ => (pair_correction k.val (B k) u) ▸ corrects hg hu (hB k)
  · rw [sum_comm]
    exact sum_nonneg fun i _ => (pair_resolvent (q i) (ν i) u) ▸ ray_corrects hg hu (hν i) (hq i)

theorem paired_normalized (hn : 0 < n) (hg : 0 < g) (hu : Ground (box n g) u)
    {w : Mode n → Fin m → ℝ} {B : Fin m → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : Mode n → ℝ} (hd : ∀ p, 0 ≤ D p)
    {α : ℝ} (h₀ : ∀ x, 0 ≤ x → symmetricPrice w B q ν (0,false) x ≤ α)
    (h : ∀ p, p ≠ (0,false) → ∀ x, 0 < x →
      symmetricPrice w B q ν p x*x ≤ 2*lambda g p*D p) :
    (𝔼 p, ∑ k, w p k * spectrum u p k.val) ≤ (𝔼 p, D p) + α*peak u := by
  rw [expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ]
  change reported u w / vol (box n g) ≤ (∑ p, D p) / vol (box n g) + _
  rw [div_le_iff₀ (vol_pos _),add_mul,div_mul_cancel₀ _ (vol_pos _).ne',
    mul_assoc α, mul_comm (peak u)]
  exact (symmetrize hg.le hu w hB hq hν).trans (total_observed hn hg hu hν hd h₀ h)

end Bilayer.Pole
