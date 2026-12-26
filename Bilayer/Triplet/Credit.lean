module

public import Bilayer.Triplet.Seed

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-! # Subtracting the first pair and retaining the scalar return

u denotes the inverse of the shifted rung energy. The full return need
not be a constant. Only the part arising from the explicit seed is moved
to the diagonal. -/

def credit (u : ℝ) := 3*u/8
def stake (z u : ℝ) := 3*z^2*u/4

def deposit (z u : ℝ) (i j : R) := ((u/2:ℝ):ℂ) • seed z i j

def balance (z u : ℝ) (i j : R) (x : Poly R) :=
  returnPart z i j x + (credit u:ℂ) • (1 : Poly R)

variable {i j : R} {z u s p b : ℝ} {x : Poly R}

theorem deposit_swap (h : i ≠ j) (z u : ℝ) : deposit z u i j = deposit z u j i := by
  rw [deposit,deposit,seed,seed,pair_swap h]

theorem deposit_le (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) :
    total (deposit z u i j) ≤ stake z u := by
  rw [deposit,total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (seed_bounds hz h).2.2 (by positivity : 0 ≤ u/2)).trans_eq
    (by unfold stake; ring)

theorem deposit_down (hz : 0 < z) (u : ℝ) (h : i ≠ j) :
    away i (pairOp z i j (deposit z u i j)) = (credit u:ℂ) • (1:Poly R) := by
  rw [deposit,map_smul,map_smul,seed_down hz h,smul_smul]
  congr 1
  unfold credit; push_cast; ring

theorem balance_le (hz : 0 < z) (h : i ≠ j) (hi : total (single i j x) ≤ s)
    (hj : total (single j i x) ≤ s) (hb : total (joint i j x + deposit z u i j) ≤ b)
    (hx : paint (single i j x) = single i j x) :
    total (balance z u i j x) ≤ fall z s b := by
  have hs := (total_nonneg _).trans hi
  have hi' : Filled i (deposit z u i j) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz h).1]
  have hj' : Filled j (deposit z u i j) := by
    rw [Filled,deposit,map_smul,(seed_bounds hz h).2.1]
  obtain ⟨hf,hg⟩ := joint_filled i j x
  have h₁ := (pair_double hz h (hf.add hi') (hg.add hj')).2.2.1.trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have h₂ := (match_prod hz h (single_filled i j x) (single_clear i j x)
    hx (single_clear j i x) (single_filled j i x)).1
  have h₃ := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by positivity))
    hj (total_nonneg _) (by positivity))
  rw [balance,returnPart,double,← deposit_down hz u h,← map_add,← map_add,
    add_right_comm, map_add, map_add]
  refine (total_add _ _).trans ((add_le_add h₁ h₃).trans_eq ?_)
  unfold fall; ring

theorem scatter_le (hz : 0 < z) (h : i ≠ j) (hi : total (single i j x) ≤ s)
    (hj : total (single j i x) ≤ s) (hp : total (joint i j x) ≤ p)
    (hx : paint (single i j x) = single i j x) :
    total (hit i (pairOp z i j (double i j x))) ≤ p + (2/3)*s^2 := by
  have hs := (total_nonneg _).trans hi
  obtain ⟨hf,hg⟩ := joint_filled i j x
  have h₁ := (pair_double hz h hf hg).2.2.2.trans hp
  have h₂ := (match_prod hz h (single_filled i j x) (single_clear i j x)
    hx (single_clear j i x) (single_filled j i x)).2
  have h₃ := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hi (by norm_num))
    hj (total_nonneg _) (by positivity))
  rw [double,map_add,map_add]
  exact (total_add _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))

theorem inverse_add_activity (hx : x 0 = 1) (i j : R) :
    localInverse i j x + (activity i x + activity j x) = 1 + double i j x := by
  rw [inverse_pair,← split_activity i j,← split_activity j i, joint_symm hx j i,
    reverseDouble,double]
  abel

def remainder (z u : ℝ) (i j : R) (x : Poly R) :=
  dressed (pairOp z i j) x 1 - seed z i j - (credit u:ℂ) • (activity i x + activity j x)

theorem remainder_eq (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1) (u : ℝ) :
    remainder z u i j x =
      localInverse i j x * pairOp z i j (single i j x) +
      localInverse i j x * pairOp z i j (single j i x) +
      hit i (pairOp z i j (double i j x)) +
      localInverse i j x * balance z u i j x -
      (credit u:ℂ) • double i j x - (credit u:ℂ) • (1 : Poly R) := by
  obtain ⟨h₁,h₂,_⟩ := pair_empty hz h (clear_one i) (clear_one j)
  obtain ⟨hb,_,_,_⟩ := pair_double hz h (double_filled i j x).1 (double_filled i j x).2
  have he : localInverse i j x * pairOp z i j (double i j x) =
      localInverse i j x * returnPart z i j x + hit i (pairOp z i j (double i j x)) := by
    conv_lhs => rw [← split_hit i (pairOp z i j (double i j x)),mul_add,
      inverse_both (filled_hit _ _) hb]
    rfl
  rw [remainder,(pair_local hz i j).localize hx,mul_one,active_pair,map_add,map_add,map_add,
    mul_add,mul_add,mul_add,inverse_both h₁ h₂,he,seed,balance,mul_add,mul_smul_comm,mul_one]
  have hw := congrArg (fun y : Poly R => (credit u:ℂ) • y) (inverse_add_activity hx i j)
  simp only [smul_add] at hw
  simp only [smul_add]
  rw [← sub_eq_iff_eq_add'.mpr hw]
  abel

def vacuumBill (z u s p b : ℝ) :=
  s*(1+s) + (p + (2/3)*s^2) + expMass s p * fall z s b + credit u * (p+s^2)

theorem vacuum_bill (hz : 0 < z) (hu : 0 ≤ u) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hb : total (joint i j x + deposit z u i j) ≤ b)
    (hfi : paint (single i j x) = single i j x) :
    total (stripVac (remainder z u i j x)) ≤ vacuumBill z u s p b := by
  have hs := (total_nonneg _).trans hi
  have hp' := (total_nonneg _).trans hp
  have ht : 0 ≤ expMass s p := by unfold expMass; positivity
  have hc : 0 ≤ credit u := by unfold credit; positivity
  obtain ⟨_,hl,hl'⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  obtain ⟨hr,_,hr'⟩ := pair_singleR hz h (single_clear j i x) (single_filled j i x)
  have hL := (inverse_right_bound hl hi).trans
    (mul_le_mul_of_nonneg_left (hl'.trans (mul_le_mul_of_nonneg_left hi (by norm_num))) (by positivity))
  have hR := (inverse_left_bound hr hj).trans
    (mul_le_mul_of_nonneg_left (hr'.trans (mul_le_mul_of_nonneg_left hj (by norm_num))) (by positivity))
  have hB := (total_mul _ _).trans
    (mul_le_mul (inverse_bound hi hj hp) (balance_le hz h hi hj hb hfi) (total_nonneg _) ht)
  have hC : total ((credit u:ℂ) • double i j x) ≤ credit u * (p+s^2) := by
    rw [total_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (double_bound hi hj hp).1 hc
  rw [remainder_eq hz h hx, map_sub, map_smul, stripVac_one, smul_zero, sub_zero]
  refine (total_strip _).trans ((total_sub _ _).trans ?_)
  exact (add_le_add ((total_add _ _).trans (add_le_add ((total_add _ _).trans
    (add_le_add ((total_add _ _).trans (add_le_add hL hR))
      (scatter_le hz h hi hj hp hfi))) hB)) hC).trans_eq (by unfold vacuumBill expMass; ring)

end Bilayer.Triplet
