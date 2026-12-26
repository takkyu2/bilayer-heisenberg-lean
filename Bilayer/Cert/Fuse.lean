module

public import Bilayer.Cert.Tangent
public import Bilayer.Order.Peak
public import Bilayer.Order.Shaped

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Cert
open Bilayer.Order

variable {n j : ℕ}


namespace Row
variable {q : Row}

variable {g : ℝ}

def spectralSum (q : Row) (u : Wave (box n g)) :=
  ∑ p, q.weight (zeta p) (parityM p) * structureF u p

theorem split_branches (u : Wave (box n g)) :
    q.spectralSum u =
      (∑ k, q.weight (gamma k) 1 * structureF u (k,false)) +
      (∑ k, q.weight (-gamma k) (-1) * structureF u (k,true)) := by
  rw [spectralSum,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,zeta,parityM,sublatticeSign,ite_true,Bool.false_eq_true,
    ite_false,one_mul,neg_one_mul,sum_add_distrib,add_comm]

theorem grid_vol (n : ℕ) (g : ℝ) : vol (box n g) = grid n * 2 :=
  vol_cells (box n g)

theorem upper_at (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u)
    (he : q.Upper) (hh : 0 ≤ val q.h) (hr : 0 ≤ val q.r) (k : Rung n) :
    q.weight (gamma k) 1 * structureF u (k,false) ≤
      (1+gamma k) * q.excl (gamma k) * (2*(planeC u + val q.h)) +
      q.excl (gamma k) * (g*rungC u + val q.r) +
      if k = 0 then q.weight 1 1 * (vol (box n g)*peak u) else 0 := by
  by_cases hk : k = 0
  · have hp : vol (box n g) * peak u = structureF u (0,false) :=
      mul_div_cancel₀ _ (vol_pos _).ne'
    rw [hk,gamma_zero,hp]
    simp [excl]
  have hir := infrared hn hg hu (k,false)
  simp only [lambda,zeta,parityM,sublatticeSign,Bool.false_eq_true,ite_false,one_mul] at hir
  have ht := tangent_plus he hh hr (abs_le.mp (gamma_bound k)).1 (gamma_lt hk)
    (structureF_nn u (k,false)) (planeC_nn hg hu) (mul_nonneg hg (rungC_nn hg hu)) (by linarith)
  rw [ite_eq_right hk]
  linarith

theorem lower_at (hn : 0 < n) (hg : 0 ≤ g) {u : Wave (box n g)}
    (hu : Ground (box n g) u)
    (he : q.Lower) (hh : 0 ≤ val q.h) (hl : 0 < val q.lo) (hl' : val q.lo ≤ g)
    (k : Rung n) :
    q.weight (-gamma k) (-1) * structureF u (k,true) ≤
      poly q.minus (-gamma k) * (planeC u + val q.h) := by
  have hir := infrared hn hg hu (k,true)
  simp only [lambda,zeta,parityM,sublatticeSign,ite_true,neg_one_mul] at hir
  obtain ⟨h₁,h₂⟩ := abs_le.mp (gamma_bound k)
  apply tangent_minus he hh hl (by linarith) (by linarith) (structureF_nn u (k,true)) (planeC_nn hg hu)
  linarith [mul_le_mul_of_nonneg_right hl' (sq_nonneg (structureF u (k,true)))]

def Verified (q : Row) (a b c : ℤ) : Prop :=
  0 < val q.lo ∧ 0 ≤ val q.h ∧ 0 ≤ val q.r ∧ 0 ≤ val q.k ∧
  q.Upper ∧ q.Lower ∧ q.checkU a ∧ q.checkT b ∧ q.checkN c

def verify (q : Row) (a b c : ℤ) (w v : ℕ) (s t : List ℤ) :=
  decide (0 < q.lo ∧ 0 ≤ q.h ∧ 0 ≤ q.r ∧ 0 ≤ q.k) &&
  Formula.cover w 92682 65536 q.plusF 0 s &&
  Formula.cover v 65537 65536 q.minusF (-65536) t &&
  q.checkU a && q.checkT b && q.checkN c

theorem verified {a b c : ℤ} {w v : ℕ} {s t : List ℤ} (h : q.verify a b c w v s t) :
    q.Verified a b c := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hl,hh,hr,hk⟩,hs⟩,ht⟩,hu⟩,hb⟩,hc⟩ := h
  refine ⟨?_,?_,?_,?_,q.upper hs,q.lower ht,hu,hb,hc⟩ <;> unfold val <;>
    first | exact div_pos (by exact_mod_cast hl) unit_pos |
      exact div_nonneg (by exact_mod_cast hh) unit_pos.le |
      exact div_nonneg (by exact_mod_cast hr) unit_pos.le |
      exact div_nonneg (by exact_mod_cast hk) unit_pos.le

variable {a b c : ℤ}

theorem spectral_le (h : q.Verified a b c) (hl' : val q.lo ≤ g) :
    ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      q.spectralSum u ≤ vol (box n g) *
        ((val b + val c/2) * (planeC u + val q.h) +
        (val a/2) * (g*rungC u + val q.r) + q.weight 1 1 * peak u) := by
  obtain ⟨hl,hh,hr,hk,he,hf,hu,hb,hc⟩ := h
  have hg := hl.le.trans hl'
  filter_upwards [eventually_gt_atTop 0,sumU hk hu,sumT hk hb,sumN hc] with n hn h₁ h₂ h₃
  intro u hu
  rw [split_branches]
  apply (add_le_add (sum_le_sum (s:=univ) fun k _ => upper_at hn hg hu he hh hr k)
    (sum_le_sum (s:=univ) fun k _ => lower_at hn hg hu hf hh hl hl' k)).trans
  simp only [sum_add_distrib,← sum_mul,sum_ite_eq',mem_univ,ite_true,grid_vol]
  have h₄ := add_nonneg (planeC_nn hg hu) hh
  have h₅ := add_nonneg (mul_nonneg hg (rungC_nn hg hu)) hr
  linarith only [mul_le_mul_of_nonneg_right h₂ h₄,mul_le_mul_of_nonneg_right h₁ h₅,
    mul_le_mul_of_nonneg_right h₃ h₄]


def Local (q : Row) : Prop :=
  Angular.Fits (val q.av) (val q.mix) (val q.rung) (val q.shift)

theorem cross_val (q : Row) : val q.cross = val q.av - val q.mix - 2 := by
  unfold val cross
  push_cast
  field_simp [unit_pos.ne']

theorem envelope (hop : q.Local) (h : q.Verified a b c) (hl : val q.lo ≤ g) :
    ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      (4*(val q.av + val q.mix)+4*val q.b)*planeC u + (val q.rung+val q.c)*rungC u +
        val q.d/4 + (1-val q.rung)/4 + val q.shift/3 ≤
        (val b + val c/2) * (planeC u + val q.h) +
        (val a/2) * (g*rungC u + val q.r) + q.weight 1 1 * peak u := by
  filter_upwards [spectral_le h hl,eventually_gt_atTop 0] with n hs hn
  intro u hu
  apply le_of_mul_le_mul_left _ (vol_pos (box n g))
  apply (shaped_filter hn (h.1.le.trans hl) hu hop (val q.b) (val q.c) (val q.d)).trans
  simp only [shapedW,← cross_val]
  exact hs u hu

end Row
end Bilayer.Cert
