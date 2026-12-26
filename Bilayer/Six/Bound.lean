module

public import Bilayer.Six.Price

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

open Pole
variable {ι : Type} [Fintype ι]

theorem fourth_charge (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (ha : Close 4 a) :
    |val u (row4 a)| ≤ val u (row4 home) := by
  rw [around_four_at hn hg hu ha,around_four_at hn hg hu (close_home _),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1728)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact compare_moment (by unfold side at hn; omega) hg hu 4 a

theorem displaced_bound (hn : 12 < side n) (hg : 0 < g) (hu : Ground (box n g) u)
    {a b c l : Coefficients} (hb : ∀ z ∈ b, Close 4 z.1) (hc : ∀ z ∈ c, Close 4 z.1)
    (hl : ∀ z ∈ l, z.1 ∈ reachSet 3)
    {h v r : ℤ} {d e : Mode n → ℝ} (he : ∀ p, e (mirrorX p) = e p)
    (hp : -8 * (𝔼 p, d p * (4+4*zeta p)) ≤ (h:ℝ))
    (hv : -8 * (𝔼 p, d p * (1+parityM p)) ≤ (v:ℝ))
    (hr : ∑ x ∈ reachSet 3, |(atCell l x:ℝ) - projection e x| ≤ (r:ℝ))
    {B : Fin 5 → List Beam} (hB : ∀ k, allowed n k.val (B k))
    {q : ι → Beam} (hq : ∀ i, (q i).fits n 0)
    {ν : ι → ℝ} (hν : ∀ i, 0 < ν i)
    {D : Mode n → ℝ} (hd : ∀ p, 0 ≤ D p)
    {α : ℝ} (h₀ : ∀ x, 0 ≤ x → symmetricPrice (stencil4 a b c d e) B q ν (0,false) x ≤ α)
    (hf : ∀ p, p ≠ (0,false) → ∀ x, 0 < x →
      symmetricPrice (stencil4 a b c d e) B q ν p x*x ≤ 2*lambda g p*D p) :
    val u (rowSum a b c l h v r) ≤ 1728 * ((𝔼 p, D p) + α*peak u) := by
  apply (rowSum_bound hn hg.le hu hb hc hl he hp hv hr).trans
  exact mul_le_mul_of_nonneg_left (paired_normalized (by unfold side at hn; omega) hg hu
    hB hq hν hd h₀ hf) (by norm_num)

end Bilayer.Dynamic.Six
