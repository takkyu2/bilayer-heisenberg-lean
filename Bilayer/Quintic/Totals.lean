module

public import Bilayer.Quintic.Point

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Quintic
open Cert

open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open Signal
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # Summing the two inequalities -/

open Signal.Totals

variable {s : Totals} {p : Price} {q : Weights} {e : ℤ} {r : ℝ}

def pays (s : Totals) (q : Weights) (e : ℤ) (g r : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
    (𝔼 k, density q e u k) ≤ s.plane * planeC u + s.u * (g*rungC u) +
      ((s.fixed:ℝ) + r*s.extra)/2 + massAt q.w * peak u

theorem sum_bound (h : s.check p) (ha : Upper p q e) (hb : Lower p q e)
    (hg : 0 ≤ g) (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) : pays s q e g r := by
  obtain ⟨h₁,h₂,_,hu,ht,ht',hd,hd'⟩ := h
  have hk : 0 ≤ (p.ka:ℝ) := by exact_mod_cast h₁
  have hk' : 0 ≤ (p.kd:ℝ) := by exact_mod_cast h₂
  let x := fee (amplitude 1 1 q.v) (amplitude 1 1 q.b) (96*e)
  filter_upwards [eventually_gt_atTop 0,sum_flat hk hu x,sum_slant hk ht x,
    otherA (p:=p) (s:=s) ht',sum_flat hk' hd 0,otherD (p:=p) (s:=s) hd'] with
    n hn hU hT hT' hD hD'
  intro u h
  rw [expect_eq_sum_div_card,card_univ]
  change _ / vol (box n g) ≤ _
  rw [div_le_iff₀ (vol_pos _),Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  apply (add_le_add (sum_le_sum (s:=univ) fun k _ => minus_at hb hn hg h hr hr' k)
    (sum_le_sum (s:=univ) fun k _ => plus_at ha hn hg h k)).trans
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq',mem_univ,ite_true]
  change (∑ k : Rung n, spent p q e (gamma k)) ≤ _ at hU
  change (∑ k : Rung n, (1+gamma k)*spent p q e (gamma k)) ≤ _ at hT
  change (∑ k : Rung n, p.perMode (gamma k)) ≤ _ at hD
  have hV : vol (box n g) = grid n * 2 := vol_cells _
  rw [hV,Totals.plane,Totals.fixed]
  push_cast
  have hp := planeC_nn hg h
  have hv := rungC_nn hg h
  have hR : 0 ≤ r := by linarith
  linarith only [mul_le_mul_of_nonneg_right hT hp,mul_le_mul_of_nonneg_right hT' hp,
    mul_le_mul_of_nonneg_right hU (mul_nonneg hg hv),hD,mul_le_mul_of_nonneg_left hD' hR]

end Bilayer.Quintic
