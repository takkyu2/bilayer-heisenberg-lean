module

public import Bilayer.Signal.Rate

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Signal
open Translation Response Bilayer.Order Bilayer.Dynamic
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}


/-! # From the two branches to a linear inequality for every large box -/

open Cert

structure Totals where
  u : ℤ
  t : ℤ
  t' : ℤ
  d : ℤ
  d' : ℤ

namespace Totals

def plane (s : Totals) := 2*(s.t+s.t')
def fixed (s : Totals) := s.d
def extra (s : Totals) := 1000*s.d'

def check (s : Totals) (p : Price) : Prop :=
  0 ≤ p.ka ∧ 0 ≤ p.kd ∧ 0 < p.ref ∧
  flat p.a p.ka s.u ∧ slant p.a p.ka s.t ∧ slant p.altA 0 s.t' ∧
    flat p.d p.kd s.d ∧ flat p.altD 0 s.d'

instance (s : Totals) (p : Price) : Decidable (s.check p) := by unfold check; infer_instance

variable {s : Totals} {p : Price} {q : Weights} {r : ℝ}

theorem otherA (h : slant p.altA 0 s.t') :
    ∀ᶠ n in atTop, (∑ k : Rung n, (1+ -gamma k)*p.rate' (-gamma k)) ≤ grid n * s.t' := by
  have he := slant_lt h
  simp only [Int.cast_zero,zero_mul,add_zero] at he
  filter_upwards [large_side (1+p.altA.length)] with n hn
  have hh := grid_slant p.altA (.inr rfl) hn
  simp only [neg_one_mul] at hh
  exact hh.trans_le (mul_le_mul_of_nonneg_left he.le (grid_pos _).le)

theorem otherD (h : flat p.altD 0 s.d') :
    ∀ᶠ n in atTop, (∑ k : Rung n, p.charge' (-gamma k)) ≤ grid n * s.extra := by
  have he := flat_lt h
  simp only [Int.cast_zero,zero_mul,add_zero] at he
  filter_upwards [large_side p.altD.length] with n hn
  have hh := grid_flat p.altD (.inr rfl) hn
  simp only [neg_one_mul] at hh
  simp only [Price.charge',← mul_sum,extra,Int.cast_mul,Int.cast_ofNat]
  linarith [hh.trans_le (mul_le_mul_of_nonneg_left he.le (grid_pos n).le)]

theorem moves (h : s.check p) : 0 < p.ratio :=
  div_pos (by exact_mod_cast h.2.2.1) (by norm_num)

def pays (s : Totals) (q : Weights) (g r : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
    (𝔼 k, value q u k) ≤ s.plane * planeC u + s.u * (g*rungC u) +
      ((s.fixed:ℝ) + r*s.extra)/2 + massAt q.w * peak u

theorem sum_bound (h : s.check p) (ha : p.Upper q) (hb : p.Lower q)
    (hg : 0 ≤ g) (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) : s.pays q g r := by
  obtain ⟨h₁,h₂,_,hu,ht,ht',hd,hd'⟩ := h
  have hk : 0 ≤ (p.ka:ℝ) := by exact_mod_cast h₁
  have hk' : 0 ≤ (p.kd:ℝ) := by exact_mod_cast h₂
  let x := fee (amplitude 1 1 q.v) (amplitude 1 1 q.b)
  filter_upwards [eventually_gt_atTop 0,sum_flat hk hu x,sum_slant hk ht x,
    otherA (p:=p) (s:=s) ht',sum_flat hk' hd 0,otherD (p:=p) (s:=s) hd'] with
    n hn hU hT hT' hD hD'
  intro u h
  rw [expect_eq_sum_div_card,card_univ]
  change _ / vol (box n g) ≤ _
  rw [div_le_iff₀ (vol_pos _),Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  apply (add_le_add (sum_le_sum (s:=univ) fun k _ => Price.minus_at hb hn hg h hr hr' k)
    (sum_le_sum (s:=univ) fun k _ => Price.plus_at ha hn hg h k)).trans
  simp only [sum_add_distrib,← sum_mul,← mul_sum,sum_ite_eq',mem_univ,ite_true]
  change (∑ k : Rung n, p.spent q (gamma k)) ≤ _ at hU
  change (∑ k : Rung n, (1+gamma k)*p.spent q (gamma k)) ≤ _ at hT
  change (∑ k : Rung n, p.perMode (gamma k)) ≤ _ at hD
  have hV : vol (box n g) = grid n * 2 := vol_cells _
  rw [hV,plane,fixed]
  push_cast
  have hp := planeC_nn hg h
  have hv := rungC_nn hg h
  have hR : 0 ≤ r := by linarith
  linarith only [mul_le_mul_of_nonneg_right hT hp,mul_le_mul_of_nonneg_right hT' hp,
    mul_le_mul_of_nonneg_right hU (mul_nonneg hg hv),hD,mul_le_mul_of_nonneg_left hD' hR]

end Totals
end Bilayer.Signal
