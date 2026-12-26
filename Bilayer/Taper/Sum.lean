module

public import Bilayer.Taper.Grid

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Angular.Taper
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ}

variable {p : Price} {d : Shift} {q w : Weights} {r : ℝ} {e : ℤ} {s v : Totals}

namespace Moving

theorem sum_bound {C : Cover} {j l : ℤ}
    (hc : 0 < C.den ∧ Signal.flat (conv C.num p.altD) 0 (C.den*j) ∧
      Angular.flat (conv C.num d.altD) (C.den*l))
    (htop : Sufficient C p.ratio g r) (h : s.check p) (hv : check v d)
    (ha : Quintic.Upper p q e) (hb : Quintic.Lower p q e)
    (hac : ∀ b, Sharp.Upper b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hbc : ∀ b, Sharp.Lower b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hg : 0 ≤ g) (hr : 1 ≤ r) : pays (shiftPrice (combine s v) (j+l)) q w e g r := by
  obtain ⟨h₁,h₂,_,hu,ht,ht',hd,hd'⟩ := h
  obtain ⟨hu₀,ht₀,ht'₀,hd₀,hd'₀⟩ := hv
  have hk : 0 ≤ (p.ka:ℝ) := by exact_mod_cast h₁
  have hk' : 0 ≤ (p.kd:ℝ) := by exact_mod_cast h₂
  let x := Quintic.fee (amplitude 1 1 q.v) (amplitude 1 1 q.b) (96*e)
  filter_upwards [eventually_gt_atTop 0,sum_flat hk hu x,sum_slant hk ht x,
    Totals.otherA (p:=p) (s:=s) ht',sum_flat hk' hd 0,Totals.otherD (p:=p) (s:=s) hd',
    grid_flat hu₀ (.inl rfl),grid_slant ht₀ (.inl rfl),grid_slant ht'₀ (.inr rfl),
    grid_flat hd₀ (.inl rfl),grid_flat hd'₀ (.inr rfl),
    radial hc.1 hc.2.1,lateral hc.1 hc.2.2] with
    n hn hU hT hT' hD hD' hu' ht₁ ht'₁ hd₁ hd'₁ hm₁ hm₂
  intro u h
  rw [expect_eq_sum_div_card,card_univ]
  change _ / vol (box n g) ≤ _
  rw [div_le_iff₀ (vol_pos _),Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib]
  apply (add_le_add (sum_le_sum (s:=univ) fun k _ => minus_at htop hb hbc hn hg h k)
    (sum_le_sum (s:=univ) fun k _ => Sharp.plus_at ha hac hn hg h k)).trans
  simp only [sum_add_distrib,← sum_mul,sum_ite_eq',mem_univ,ite_true]
  change (∑ k : Rung n, Quintic.spent p q e (gamma k)) ≤ _ at hU
  change (∑ k : Rung n, (1+gamma k)*Quintic.spent p q e (gamma k)) ≤ _ at hT
  change (∑ k : Rung n, p.perMode (gamma k)) ≤ _ at hD
  simp only [one_mul,neg_one_mul] at hu' ht₁ ht'₁ hd₁ hd'₁
  have hV : vol (box n g) = grid n * 2 := vol_cells _
  have hm' := moved hr hD' hm₁
  have hmx : ∑ k : Rung n, 1000*(weight k*horner (-gamma k) d.altD) ≤
      1000 * (grid n * v.d') := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hd'₁ (by norm_num)
  have hm'' := moved hr hmx hm₂
  rw [hV,shiftPrice,combine,Totals.plane,Totals.fixed,Totals.extra]
  rw [Totals.extra] at hm'
  push_cast at hm' ⊢
  have hp := planeC_nn hg h
  have hv := rungC_nn hg h
  linarith only [mul_le_mul_of_nonneg_right hT hp,mul_le_mul_of_nonneg_right hT' hp,
    mul_le_mul_of_nonneg_right hU (mul_nonneg hg hv),hD,hm',
    mul_le_mul_of_nonneg_right ht₁ hp,mul_le_mul_of_nonneg_right ht'₁ hp,
    mul_le_mul_of_nonneg_right hu' (mul_nonneg hg hv),hd₁,hm'']

end Moving

theorem sum_bound {C : Cover} {j l : ℤ} (hc : priced C p d j l) (h : s.check p) (hv : check v d)
    (ha : Quintic.Upper p q e) (hb : Quintic.Lower p q e)
    (hac : ∀ b, Sharp.Upper b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hbc : ∀ b, Sharp.Lower b (Sharp.endpoint b p d) (Sharp.lifted b q w) e)
    (hg : 0 ≤ g) (hr : 1 ≤ r) (hr' : p.ratio ≤ r*g) : pays (shiftPrice (combine s v) (j+l)) q w e g r :=
  Moving.sum_bound (C:=C) (j:=j) (l:=l) ⟨hc.1.1,hc.2⟩
    (fun _ hz => covers hc.1 (Totals.moves h) hz hg hr hr') h hv ha hb hac hbc hg hr

end Bilayer.Angular.Taper
