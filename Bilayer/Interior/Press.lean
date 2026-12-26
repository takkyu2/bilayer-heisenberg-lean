module

public import Bilayer.Interior.Total
public import Bilayer.Paths.Both

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Function Marker

variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y w v x' y' : Poly R} {i j : R} {M N S : Finset R}
variable {z u : ℝ}

open Spin Corner Paths

variable {a b a' b' B : ℝ} {d e : Poly R}

def press (a b B : ℝ) := 1 + a + b + (B + 61/100*a*b)

theorem main_term (hz : 0 < z) (h : i ≠ j)
    (hs : Lies S v) (hvi : i ∈ S) (hvj : j ∈ S)
    (hi : total (single i j x) ≤ a) (hj : total (single j i x) ≤ b)
    (hp : total (joint i j x + deposit z u i j) ≤ B)
    (h₀ : Isotropic (single i j x)) (h₁ : Isotropic (single j i x))
    (hi' : total (single i j x + d) ≤ a') (hj' : total (single j i x + e) ≤ b') :
    total ((localInverse i j x - deposit z u i j - d - e) * sink z i j v -
      balance z u i j x * v) ≤
      (1+a'+b'+(B+61/100*a*b)) * (1/(2*z^2)*total (tracePair i j v)) +
        dropPair z a b B * total v := by
  let X := single i j x
  let Y := single j i x
  let Z := both z u i j x
  let W := 1 - (X+d) - (Y+e) - Z
  have hw : total W ≤ 1+a'+b'+B := by
    exact (total_sub ..).trans (add_le_add ((total_sub ..).trans
      (add_le_add ((total_sub ..).trans (add_le_add total_one.le hi')) hj')) hp)
  have ht := (total_mul W (sink z i j v)).trans
    (mul_le_mul_of_nonneg_right hw (total_nonneg _))
  have hq := q_pos hz
  have hx := total_nonneg (tracePair i j v)
  have he := total_nonneg v
  have hxy := mul_le_mul hi hj (total_nonneg _) ((total_nonneg _).trans hi)
  have hc := total_diff hz h hs hvi hvj
    (show EndPiece i j X from ⟨single_filled ..,single_clear ..,h₀⟩)
    (show EndPiece j i Y from ⟨single_filled ..,single_clear ..,h₁⟩)
  have hc' : total (X*Y*sink z i j v - sink z i j (X*Y)*v) ≤
      61/100*(a*b)*(1/(2*z^2)*total (tracePair i j v)) +
      (a*b/3)/(2*q z)*total v := by
    apply hc.trans
    rw [mul_assoc (61/100:ℝ) (total X)]
    gcongr
  obtain ⟨hf,hg⟩ := filled_both hz h u x
  have hb := (pair_double hz h hf hg).2.2.1.trans (mul_le_mul_of_nonneg_left hp (by positivity))
  have hb' : total (sink z i j Z * v) ≤ (1/(2*q z)*B)*total v :=
    (total_mul ..).trans (mul_le_mul_of_nonneg_right hb he)
  have hr : total (sink z i j v) = 1/(2*z^2)*total (tracePair i j v) :=
    total_return hz h (hs.filled hvi) (hs.filled hvj)
  rw [hr] at ht
  have eq : (localInverse i j x - deposit z u i j - d - e) * sink z i j v -
      balance z u i j x * v =
      (W * sink z i j v - sink z i j Z * v) +
      (X * Y * sink z i j v - sink z i j (X * Y) * v) := by
    rw [inverse_pair,reverseDouble,balance_eq hz h]
    dsimp [W,X,Y,Z,both]
    ring
  rw [eq]
  refine (total_add ..).trans ((add_le_add ((total_sub ..).trans (add_le_add ht hb')) hc').trans_eq ?_)
  unfold dropPair
  ring

end Bilayer.Triplet.Cluster.Interior
