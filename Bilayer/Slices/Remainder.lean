module

public import Bilayer.Slices.Votes
public import Bilayer.Slices.Bands

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Slices
open Function Translation Compact Weighted

variable {n j m : ℕ} {s : Units} {c : Chart} {z g t : ℝ}
variable {a b : Item} {V W X Y Z : Plan} {L : Records}

/-! # An exact partition of the remainder -/

variable {k q : ℕ} {F : ℕ → Rows}

theorem cleared (s : Units) (m q : ℕ) (V : Plan) :
    above m (runPlan s (retain m q V)) = [] := by
  have he : later m (retain m q V) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have h : a ∈ cap m V := votes_mem ha
    have h' : a.deg ≤ m := Nat.ble_eq.mp (List.mem_filter.mp h).2
    simp [Nat.ble_eq,not_le.mpr (Nat.lt_add_one_of_le h')]
  rw [runPlan,← expand_upper,later_realize,he]
  rfl

theorem accounted (hv : Valid n z t (runPlan s V))
    (ha : sumPlan s (reject m q V) ≤ j) :
    total (stripVac (copies n (calcSum n z t (runPlan s (reject m q V))))) ≤
      (Fintype.card (Rung n):ℝ) * (2*cash j) := by
  rw [calc_eq]
  exact (total_strip _).trans ((total_copies _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ((paid_reject (paid_iff.mpr hv) _ _).sum_bound.trans
      (cash_mono ha)) (by norm_num)) (by positivity)))

theorem deduct (ht : 0 < t) (hg : t⁻¹ = 48*g) (hm : bounded m (raw L))
    (he : copies n (calcSum n z t (runPlan s V)) =
      (2:ℂ) • vacuumColumn z (centre n z t (Compact.expand (raw L)))) (q : ℕ) :
    (48:ℂ) • residual g z (centre n z t (Compact.expand (raw L))) =
      (∑ j ∈ range (m+1), chunk n z t (Compact.expand (raw L)) (runPlan s (retain m q V)) j) +
        (24:ℂ) • stripVac (copies n (calcSum n z t (runPlan s (reject m q V)))) := by
  have hm' := within_expand hm
  simp only [within,List.all_eq_true,decide_eq_true_eq] at hm'
  have h₁ := expansion ht n z (Compact.expand (raw L)) (runPlan s (retain m q V)) hm'
  rw [cleared,show calcSum n z t [] = 0 by rfl,map_zero,map_zero,smul_zero,add_zero] at h₁
  rw [calc_eq,← eval_retain m q,map_add] at he
  rw [calc_eq,eq_sub_of_add_eq he,smul_sub,← add_sub_assoc,map_sub,← Complex.ofReal_inv,
    hg,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_smul,smul_smul (24:ℂ) (2:ℂ),
    show (24:ℂ)*2 = 48 by norm_num,← smul_add,map_smul,map_smul] at h₁
  rw [calc_eq]
  exact sub_eq_iff_eq_add.mp h₁

end Bilayer.Triplet.Cluster.Diagram.Slices
