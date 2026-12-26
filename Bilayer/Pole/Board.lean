module

public import Bilayer.Pole.Tile
public import Bilayer.Pole.Pair

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000

variable {ι : Type} [Fintype ι]

theorem tip_mean (s : Bool) (c : ℝ) (p : Mode n) :
    bothDirections (tip s c).weight p =
      if p.2 = s then c^2*(4*((zeta p)^3+3*zeta p*Angular.weight p.1)-3*zeta p) else 0 := by
  simp only [show (tip s c).weight (n := n) = (tile s 0 0 c).weight from funext (tip_weight _ _)]
  rw [tile_weight]
  simp [angular3]

theorem sum_mean (D : ℕ) (B : List Beam) (p : Mode n) :
    bothDirections (correction D B) p =
      (-1:ℝ)^(D/2) * (B.map fun b => bothDirections b.weight p).sum := by
  induction B with
  | nil => simp [correction,bothDirections]
  | cons b B ih =>
    simp only [bothDirections,correction,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem angular_bound (hn : 12 < side n) (hg : 0 < g) (hu : Ground (box n g) u)
    {a b l : Coefficients} (hb : ∀ z ∈ b, Close 4 z.1) (hl : ∀ z ∈ l, z.1 ∈ reachSet 3)
    {c h v r : ℤ} {d e : Mode n → ℝ} (he : ∀ p, e (mirrorX p) = e p)
    (hp : -8 * (𝔼 p, d p * (4+4*zeta p)) ≤ (h:ℝ))
    (hv : -8 * (𝔼 p, d p * (1+parityM p)) ≤ (v:ℝ))
    (hr : ∑ x ∈ reachSet 3, |(atCell l x:ℝ) - projection e x| ≤ (r:ℝ))
    {B : Fin 5 → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : Mode n → ℝ} (hd : ∀ p, 0 ≤ D p)
    {α : ℝ} (h₀ : ∀ x, 0 ≤ x → symmetricPrice (prices a b c d e) B q ν (0,false) x ≤ α)
    (hf : ∀ p, p ≠ (0,false) → ∀ x, 0 < x →
      symmetricPrice (prices a b c d e) B q ν p x*x ≤ 2*lambda g p*D p) :
    Lin.val u (estimate a b l c h v r) ≤ 96 * ((𝔼 p, D p) + α*peak u) := by
  apply (estimate_le hn hg.le hu a b hl c hp hv hr).trans
  rw [localPrice_eq hn hg.le hu _ _ _ _ _ hb he]
  exact mul_le_mul_of_nonneg_left (paired_normalized (by unfold side at hn; omega) hg hu
    hB hq hν hd h₀ hf) (by norm_num)

end Bilayer.Pole
