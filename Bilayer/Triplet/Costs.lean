module

public import Bilayer.Triplet.Factors

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet


variable {R : Type} [Fintype R] [DecidableEq R]

/-!
# Joint bounds retaining the mass shared by the two endpoints

The disjoint pieces at either vertex have mass at most s and the common
part at most p. The estimates keep p and s linked until the final
one-variable polynomial test.
-/

def expMass (s p : ℝ) := 1 + 2*s + (p + s^2)
def doubleCost (z s p : ℝ) := 1 + expMass s p * (1/(2*z^2))
def annihilation (z s p : ℝ) := 1/(2*z^2) * (p + s^2)

def emptyCost (z s p : ℝ) :=
  3/2 * z^2 + s * (1+s) + doubleCost z s p * (p+s^2)

def singleCost (z s p : ℝ) :=
  (1+s)/2 + doubleCost z s p*s + s/2 + (1+s)*annihilation z s p

def occupiedCost (z s p : ℝ) := doubleCost z s p + annihilation z s p

variable {z s p : ℝ} {i j : R} {x y : Poly R}

theorem doubleCost_nonneg (z : ℝ) (hs : 0 ≤ s) (hp : 0 ≤ p) : 0 ≤ doubleCost z s p := by
  unfold doubleCost expMass; positivity

theorem inverse_scatter (hz : 0 < z) (h : i ≠ j)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hyi : Filled i y) (hyj : Filled j y) :
    total (localInverse i j x * pairOp z i j y) ≤ doubleCost z s p * total y := by
  let v := pairOp z i j y
  obtain ⟨hb,_,hc,hd⟩ := pair_double hz h hyi hyj
  have hs := (total_nonneg _).trans hi
  have hp' := (total_nonneg _).trans hp
  have he : 0 ≤ expMass s p := by unfold expMass; positivity
  have eq : localInverse i j x * v = localInverse i j x * away i v + hit i v := by
    conv_lhs => rw [← split_hit i v,mul_add,inverse_both (filled_hit _ _) hb]
  rw [eq]
  refine (total_add _ _).trans ?_
  exact (add_le_add ((total_mul _ _).trans
    (mul_le_mul (inverse_bound hi hj hp) hc (total_nonneg _) he)) hd).trans_eq
      (by unfold doubleCost expMass; ring)

theorem vacuum_cost (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) :
    total (stripVac (dressed (pairOp z i j) x 1)) ≤ emptyCost z s p := by
  have hs := (total_nonneg _).trans hi
  have hp' := (total_nonneg _).trans hp
  obtain ⟨h₁,h₂,h₃⟩ := pair_empty hz h (clear_one i) (clear_one j)
  obtain ⟨_,hl,hl'⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  obtain ⟨hr,_,hr'⟩ := pair_singleR hz h (single_clear j i x) (single_filled j i x)
  have hd := inverse_scatter hz h hi hj hp (double_filled i j x).1 (double_filled i j x).2
  have hc := doubleCost_nonneg z hs hp'
  have hb : 0 ≤ 1+s := by positivity
  refine (total_strip _).trans ?_
  rw [(pair_local hz i j).localize hx,mul_one,active_pair,map_add,map_add,map_add,
    mul_add,mul_add,mul_add,inverse_both h₁ h₂]
  rw [total_one,mul_one] at h₃
  have hL := (inverse_right_bound hl hi).trans
    (mul_le_mul_of_nonneg_left (hl'.trans (mul_le_mul_of_nonneg_left hi (by norm_num))) hb)
  have hR := (inverse_left_bound hr hj).trans
    (mul_le_mul_of_nonneg_left (hr'.trans (mul_le_mul_of_nonneg_left hj (by norm_num))) hb)
  have hD := hd.trans (mul_le_mul_of_nonneg_left (double_bound hi hj hp).1 hc)
  exact (total_add _ _).trans ((add_le_add ((total_add _ _).trans
    (add_le_add ((total_add _ _).trans (add_le_add h₃ hL)) hR)) hD).trans_eq
    (by unfold emptyCost; ring))

theorem dressed_single (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hyi : Filled i y) (hyj : Clear j y) :
    total (dressed (pairOp z i j) x y) ≤ ((1+s)/2 + doubleCost z s p*s) * total y := by
  obtain ⟨_,hl,hl'⟩ := pair_singleL hz h hyi hyj
  have hs := (total_nonneg _).trans hi
  have hn := doubleCost_nonneg z hs ((total_nonneg _).trans hp)
  have hL := (inverse_right_bound hl hi).trans (mul_le_mul_of_nonneg_left hl' (by positivity))
  have hd := inverse_scatter hz h hi hj hp (hyi.mul_right (single j i x))
    ((single_filled j i x).mul y)
  have hD := hd.trans (mul_le_mul_of_nonneg_left ((total_mul _ _).trans
    (mul_le_mul_of_nonneg_right hj (total_nonneg _))) hn)
  rw [(pair_local hz i j).localize hx,localFactor_left hyi,map_add,mul_add]
  exact (total_add _ _).trans ((add_le_add hL hD).trans_eq (by ring))

theorem dressed_double (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hyi : Filled i y) (hyj : Filled j y) :
    total (dressed (pairOp z i j) x y) ≤ doubleCost z s p * total y := by
  rw [(pair_local hz i j).localize hx,localFactor_left hyi,
    (single_filled j i x).mul_zero hyj,add_zero]
  exact inverse_scatter hz h hi hj hp hyi hyj

def returnPart (z : ℝ) (i j : R) (x : Poly R) :=
  away i (pairOp z i j (double i j x))

theorem hat_left (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hyi : Filled i y) :
    dressed (pairOp z i j) x 1 * y =
      pairOp z i j (single i j x) * y + localInverse i j x * (returnPart z i j x * y) := by
  obtain ⟨hf,_,_⟩ := pair_empty hz h (clear_one i) (clear_one j)
  obtain ⟨_,hl,_⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  obtain ⟨hr,_,_⟩ := pair_singleR hz h (single_clear j i x) (single_filled j i x)
  let v := pairOp z i j (double i j x)
  have he : v*y = returnPart z i j x * y := by
    change v*y = away i v * y
    rw [away_eq,sub_mul,(filled_hit _ _).mul_zero hyi,sub_zero]
  rw [(pair_local hz i j).localize hx,mul_one,active_pair,map_add,map_add,map_add,
    mul_assoc,add_mul,add_mul,add_mul,hf.mul_zero hyi,hr.mul_zero hyi,he,zero_add,
    add_zero,mul_add,inverse_both (hyi.mul_right _) (hl.mul y)]

theorem return_bound (hz : 0 < z) (h : i ≠ j)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) :
    total (returnPart z i j x) ≤ annihilation z s p := by
  have hd := pair_double hz h (double_filled i j x).1 (double_filled i j x).2
  exact hd.2.2.1.trans (mul_le_mul_of_nonneg_left (double_bound hi hj hp).1 (by positivity))

theorem hat_single (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hyi : Filled i y) :
    total (dressed (pairOp z i j) x 1 * y) ≤ (s/2 + (1+s)*annihilation z s p) * total y := by
  have hs := (total_nonneg _).trans hi
  obtain ⟨_,_,hl⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  have hL := (total_mul _ y).trans (mul_le_mul_of_nonneg_right
    (hl.trans (mul_le_mul_of_nonneg_left hi (by norm_num))) (total_nonneg _))
  have hR := (inverse_left_bound (hyi.mul_right (returnPart z i j x)) hj).trans
    (mul_le_mul_of_nonneg_left ((total_mul _ _).trans
      (mul_le_mul_of_nonneg_right (return_bound hz h hi hj hp) (total_nonneg _))) (by positivity))
  rw [hat_left hz h hx hyi]
  exact (total_add _ _).trans ((add_le_add hL hR).trans_eq (by ring))

theorem hat_double (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hyi : Filled i y) (hyj : Filled j y) :
    total (dressed (pairOp z i j) x 1 * y) ≤ annihilation z s p * total y := by
  obtain ⟨_,hl,_⟩ := pair_singleL hz h (single_filled i j x) (single_clear i j x)
  rw [hat_left hz h hx hyi,hl.mul_zero hyj,zero_add,
    inverse_both (hyi.mul_right _) (hyj.mul_right _)]
  exact (total_mul _ _).trans
    (mul_le_mul_of_nonneg_right (return_bound hz h hi hj hp) (total_nonneg _))

theorem fluct_single (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hyi : Filled i y) (hyj : Clear j y) :
    total (fluct (pairOp z i j) x y) ≤ singleCost z s p * total y := by
  rw [fluct_eq]
  exact (total_sub _ _).trans ((add_le_add (dressed_single hz h hx hi hj hp hyi hyj)
    (hat_single hz h hx hi hj hp hyi)).trans_eq (by unfold singleCost; ring))

theorem fluct_occupied (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) (hyi : Filled i y) (hyj : Filled j y) :
    total (fluct (pairOp z i j) x y) ≤ occupiedCost z s p * total y := by
  rw [fluct_eq,occupiedCost,add_mul]
  exact (total_sub _ _).trans (add_le_add (dressed_double hz h hx hi hj hp hyi hyj)
    (hat_double hz h hx hi hj hp hyi hyj))

theorem fluct_cost (hz : 0 < z) (h : i ≠ j) (hx : x 0 = 1)
    (hi : total (single i j x) ≤ s) (hj : total (single j i x) ≤ s)
    (hp : total (joint i j x) ≤ p) {K : ℝ}
    (h₁ : singleCost z s p ≤ K) (h₂ : occupiedCost z s p ≤ 2*K) (y : Poly R) :
    total (fluct (pairOp z i j) x y) ≤ K * (total (hit i y) + total (hit j y)) := by
  refine double_hit_bound (fun _ a b => (pair_local hz i j).fluct_vanish a b x) ?_ ?_ ?_ y
  · exact fun w wi wj => (fluct_single hz h hx hi hj hp wi wj).trans
      (mul_le_mul_of_nonneg_right h₁ (total_nonneg _))
  · intro w wj wi
    rw [pair_swap h]
    rw [joint_symm hx] at hp
    exact (fluct_single hz h.symm hx hj hi hp wj wi).trans
      (mul_le_mul_of_nonneg_right h₁ (total_nonneg _))
  · exact fun w wi wj => (fluct_occupied hz h hx hi hj hp wi wj).trans
      (mul_le_mul_of_nonneg_right h₂ (total_nonneg _))

end Bilayer.Triplet
