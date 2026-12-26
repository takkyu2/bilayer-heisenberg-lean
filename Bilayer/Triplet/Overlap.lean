module

public import Bilayer.Triplet.Improved

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Remote occupied sites cannot be recreated -/

variable {i j k : R} {z u s b : ℝ} {x y : Poly R}

theorem pair_away (hz : 0 < z) (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) (x : Poly R) :
    away k (pairOp z i j x) = pairOp z i j (away k x) := by
  rw [away_eq,away_eq,map_sub]
  congr 1
  induction x using induction_on with
  | sum f ih => simp only [map_sum,ih]
  | scale c x ih => simp only [map_smul,ih]
  | basis a =>
    rw [hit_ket]
    by_cases hm : a k ≠ 0 <;>
      simp [col_formula hz h,map_sum,map_smul,hit_ket,mem_occ,writePair,hi,hj,hm]

theorem filled_omit (h : Filled k x) (y : Poly R) : x*y = x*away k y := by
  rw [away_eq,mul_sub,h.mul_zero (filled_hit _ _),sub_zero]

theorem balance_symm (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1) (u : ℝ) :
    balance z u i j x = balance z u j i x := by
  have he : double j i x = double i j x := by
    rw [double,double,joint_symm hx j i,mul_comm]
  obtain ⟨ha,hb,_⟩ := pair_double hz h (double_filled i j x).1 (double_filled i j x).2
  unfold Clear at hb
  unfold Filled at ha
  rw [away_eq,map_sub,ha,sub_eq_zero] at hb
  rw [balance,balance,returnPart,returnPart,he,← pair_swap h]
  rw [away_eq,away_eq,hb]


theorem balance_away (hz : 0 < z) (h : i ≠ j) (h₁ : k ≠ i) (h₂ : k ≠ j)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hb : total (joint i j x + deposit z u i j) ≤ b)
    (hx : paint (single i j x) = single i j x) :
    total (away k (balance z u i j x)) +
        (1/(2*z^2)) * total (hit k (joint i j x + deposit z u i j)) ≤ fall z s b := by
  have hs := (total_nonneg _).trans hi
  have hi' : Filled i (deposit z u i j) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz h).1]
  have hj' : Filled j (deposit z u i j) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz h).2.1]
  obtain ⟨hf,hg⟩ := joint_filled i j x
  have hbase := (pair_double hz h ((hf.add hi').away' k) ((hg.add hj').away' k)).2.2.1
  have hprod := (match_prod hz h (single_filled i j x) (single_clear i j x)
    hx (single_clear j i x) (single_filled j i x)).1
  have hpr := (total_away k _).trans (hprod.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity)) hj (total_nonneg _) (by positivity)))
  have he (v : Poly R) : away k (away i (pairOp z i j v)) = away i (pairOp z i j (away k v)) := by
    rw [away_eq i,map_sub,← hit_away_comm,pair_away hz h h₁ h₂,away_eq i]
  rw [balance,returnPart,double,← deposit_down hz u h,← map_add,← map_add,
    add_right_comm,map_add,map_add,map_add,he]
  have hsum := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/(2*z^2))
  rw [total_split k,mul_add] at hsum
  apply le_trans (add_le_add (total_add _ _) le_rfl)
  unfold fall
  linear_combination hbase + hpr + hsum

end Bilayer.Triplet
