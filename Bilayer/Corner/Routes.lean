module

public import Bilayer.Corner.Sides

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Corner
open Function Translation Spin


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u A B : ℝ}

/-! # The terms and charges paired at each destination -/

def routeI (z u : ℝ) (i : Rung n) (M : Finset (Rung n)) (Y : BellVec n) (j k : Rung n) :=
  if k ∉ M then innerPart z i j (deposit z u j k) Y else 0

def routeO (z u : ℝ) (i : Rung n) (M : Finset (Rung n)) (Y : BellVec n) (f k : Rung n) :=
  if k ∉ M then outerPart z i f (deposit z u f k) Y else 0

def payI (u : ℝ) (i : Rung n) (M : Finset (Rung n)) (Y : BellVec n) (j k : Rung n) :=
  if k ∉ M then Real.sqrt 3*u/8 * total (tracePair i j Y) else 0

def payO (u : ℝ) (M : Finset (Rung n)) (Y : BellVec n) (_f k : Rung n) :=
  if k ∉ M then (u/8)*total Y else (7*u/32)*total Y

theorem routes (z u : ℝ) (i j : Rung n) (M T : Finset (Rung n)) (Y : BellVec n) :
    shiftIn z u i j T M Y = ∑ k ∈ T, routeI z u i M Y j k ∧
    shiftOut z u i j T M Y = ∑ k ∈ T, routeO z u i M Y j k := by
  constructor
  · rw [shiftIn,reserve,innerPart,sum_mul]
    simp only [routeI,innerPart,← sum_filter,← sdiff_eq_filter]
  rw [shiftOut,reserve,outerPart,sum_mul,map_sum,map_sum,← sum_neg_distrib]
  simp only [routeO,outerPart,← sum_filter,← sdiff_eq_filter]

theorem pays (u : ℝ) (i j : Rung n) (M T : Finset (Rung n)) (Y : BellVec n) :
    feeIn u i j T M Y = ∑ k ∈ T, payI u i M Y j k ∧
    feeOut u T M Y = ∑ k ∈ T, payO u M Y j k := by
  constructor
  · simp only [feeIn,payI,← sum_filter,← sdiff_eq_filter,sum_const,nsmul_eq_mul,mul_assoc]
  simp only [feeOut,payO,sum_ite,← sdiff_eq_filter,not_not,
    show T.filter (· ∈ M) = T ∩ M by ext; simp,sum_const,nsmul_eq_mul]
  ring

theorem sum_move (z u : ℝ) (Y : BellVec n) (hi : i ∈ M) :
    ∑ j ∈ links i, move z u M Y i j = ∑ j ∈ links i ∩ M, ∑ k ∈ inside M i j,
      (routeI z u i M Y j k + routeO z u i M Y (i-j+k) k) := by
  rw [← sum_sides]
  simp only [move,ite_eq_left hi]
  rw [sum_ite,← sdiff_eq_filter,show (links i).filter (· ∈ M) = links i ∩ M by ext; simp]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => (routes ..).1) (sum_congr rfl fun _ _ => (routes ..).2)

theorem sum_fee (u : ℝ) (Y : BellVec n) (hi : i ∈ M) :
    ∑ j ∈ links i, fee u M Y i j = ∑ j ∈ links i ∩ M, ∑ k ∈ inside M i j,
      (payI u i M Y j k + payO u M Y (i-j+k) k) := by
  rw [← sum_sides]
  simp only [fee,ite_eq_left hi]
  rw [sum_ite,← sdiff_eq_filter,show (links i).filter (· ∈ M) = links i ∩ M by ext; simp]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ => (pays ..).1) (sum_congr rfl fun j _ => (pays u i j M _ Y).2)

end Bilayer.Triplet.Cluster.Corner
