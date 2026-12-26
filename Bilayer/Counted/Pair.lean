module

public import Bilayer.Counted.Charge

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Counted
open Function Translation

open Spin Paths

variable {n : ℕ} {M : Finset (Rung n)} {i : Rung n}
variable {Y C : BellVec n} {z u v A B G K g : ℝ}

variable {j : Rung n}

/-! # When only two rungs are occupied the pure trace is projected out -/

theorem vacuum_only {R : Type} [Fintype R] [DecidableEq R] {x : Poly R}
    (hx : Lies ∅ x) : stripVac x = 0 := by
  ext k
  by_cases h : k = 0
  · simp [h]
  have he : x k = 0 := by
    by_contra hh
    exact h (by simpa using hx k hh)
  simp [h,he]

theorem strip_return (hz : 0 < z) (h : i ≠ j) (hy : Lies M Y) (hi : i ∈ M) (hj : j ∈ M)
    (hm : M.card ≤ 2) :
    stripVac (away i (pairOp z i j Y)) = 0 := by
  have hM : M = {i,j} := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · exact Finset.insert_subset hi (Finset.singleton_subset_iff.mpr hj)
    simpa [h] using hm
  have he := lies_trace hy i j
  rw [hM] at he
  simp [h] at he
  rw [pair_return hz h (hy.filled hi) (hy.filled hj),map_smul,vacuum_only he,smul_zero]

def pairRate (z u A B : ℝ) :=
  let a := singleMax z u A
  (1 + (loadPair a a (fullMax z u B)-1)*(1/(2*q z)) + balanceMax z u A B + credit u)/2

theorem pair_charge (hc : Control z u A B C) (hn : 0 < n) (hz : 0 < z) (hu : 0 ≤ u)
    (hj : j ∈ links i) (hi : i ∈ M) (hj' : j ∈ M) (hy : Lies M Y) (hm : M.card ≤ 2) :
    total (stripVac (bill z u i j (trimmed M i j C) Y)) ≤ 2 * pairRate z u A B * total Y := by
  have h := link_ne hj
  let x := trimmed M i j C
  have h₁ := hc.trimmed_general hn hz hu M hj
  have h₂ := hc.trimmed_general hn hz hu M (link_symm hj)
  rw [trimmed_swap] at h₂
  have h₃ := hc.trimmed_full hn hz hu M hj
  have hL : total (localInverse i j x - 1) ≤
      loadPair (singleMax z u A) (singleMax z u A) (fullMax z u B) - 1 := by
    have he := Corner.inverse_small (z:=z) (u:=0) h₁ h₂
      (B:=fullMax z u B) (by simpa [deposit] using h₃)
    simpa [deposit,singleMax,x] using he
  have hD := (pair_double hz h (hy.filled hi) (hy.filled hj')).2.2
  let E := away i (pairOp z i j Y)
  have hp := (total_nonneg _).trans hL
  have hd := (total_mul (localInverse i j x - 1) E).trans (mul_le_mul hL hD.1 (total_nonneg E) hp)
  have hf := (total_mul _ Y).trans
    (mul_le_mul_of_nonneg_right (hc.trimmed_balance hn hz hu M hj) (total_nonneg _))
  have h₀ : 0 ≤ credit u := by unfold credit; positivity
  rw [internal_formula hz h (trimmed_vac _ _ _ _) u (hy.filled hi) (hy.filled hj')]
  have hr : localInverse i j x * E = (localInverse i j x - 1) * E + E := by
    rw [sub_mul,one_mul,sub_add_cancel]
  rw [hr,← add_assoc,add_sub_right_comm,add_sub_right_comm,map_add,
    show stripVac E = 0 from strip_return hz h hy hi hj' hm,add_zero]
  refine (total_strip _).trans ((total_sub _ _).trans ?_)
  rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
  exact (add_le_add ((total_sub _ _).trans (add_le_add ((total_add _ _).trans
    (add_le_add hD.2 hd)) hf)) le_rfl).trans_eq (by unfold pairRate; ring)

end Bilayer.Triplet.Cluster.Counted
