module

public import Bilayer.Six.Displaced
public import Bilayer.Pole.Board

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

def fourthRows (l : Coefficients) : Lin := l.flatMap fun z => Lin.mul z.2 (row4 z.1)

theorem fourth_rows (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {l : Coefficients} (hl : ∀ z ∈ l, Close 4 z.1) :
    val u (fourthRows l) = 1728 * 𝔼 p, onGrid (planeTest l) p * spectrum u p 4 := by
  induction l with
  | nil => simp [fourthRows,planeTest_nil]
  | cons z l ih =>
    have h := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    change val u (Lin.mul z.2 (row4 z.1) ++ fourthRows l) = _
    simp only [val_append,val_mul,around_four_at hn hg hu (hl z (by simp)),h,
      planeTest_cons,add_mul,mul_assoc,expect_add_distrib,← mul_expect,orbit_mean]
    ring

def stencil4 (a b c : Coefficients) (d e : Mode n → ℝ) (p : Mode n) : Fin 5 → ℝ :=
  ![onGrid (planeTest a) p,d p,onGrid (planeTest b) p,e p,onGrid (planeTest c) p]

def rowSum (a b c l : Coefficients) (h v r : ℤ) : Lin :=
  Lin.mul 18 (revive (estimate a b l 0 h v r)) ++ fourthRows c

theorem rowSum_bound (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {a b c l : Coefficients} (hb : ∀ z ∈ b, Close 4 z.1)
    (hc : ∀ z ∈ c, Close 4 z.1) (hl : ∀ z ∈ l, z.1 ∈ reachSet 3)
    {h v r : ℤ} {d e : Mode n → ℝ} (he : ∀ p, e (mirrorX p) = e p)
    (hp : -8 * (𝔼 p, d p * (4+4*zeta p)) ≤ (h:ℝ))
    (hv : -8 * (𝔼 p, d p * (1+parityM p)) ≤ (v:ℝ))
    (hr : ∑ x ∈ reachSet 3, |(atCell l x:ℝ) - projection e x| ≤ (r:ℝ)) :
    val u (rowSum a b c l h v r) ≤
      1728 * 𝔼 p, ∑ k, stencil4 a b c d e p k * spectrum u p k.val := by
  rw [rowSum,val_append,val_mul,val_revive,fourth_rows hn hg hu hc]
  have h₁ := estimate_le hn hg hu a b hl 0 hp hv hr
  rw [localPrice_eq hn hg hu _ _ _ _ _ hb he] at h₁
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ (↑(18:ℤ):ℝ))) le_rfl) ?_
  simp only [Fin.sum_univ_five,stencil4,prices,Matrix.cons_val_zero,Matrix.cons_val_one,
    Fin.val_zero,Fin.val_one,expect_add_distrib]
  norm_num
  ring_nf
  exact le_rfl

end Bilayer.Dynamic.Six
