module

public import Bilayer.Flips.Mix

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Dynamic.Flips
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open scoped BigOperators

variable {P : Period} {n : ℕ} {g : ℝ}
variable {i j k l : Site P} {u : Wave P} {z : ℂ}

theorem fifth (hz : ‖z‖ = 1) (h : aligned z u) (hs : Singlet u)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (i : Site P) :
    15 * diag u i j k l = twoD u i j k l + twoD u i k j l + twoD u i l j k := by
  have h₂ := combine hz h i k j l
  have h₃ := combine hz h i l j k
  rw [← diag_middle] at h₂
  rw [← diag_roll] at h₃
  linarith only [combine hz h i j k l,h₂,h₃,sum_three (i:=i) hs hjk hjl hkl]

theorem thirty (hz : ‖z‖ = 1) (h : aligned z u) (hs : Singlet u)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) (i : Site P) :
    30 * mixed u i j k l = 4 * twoD u i j k l - twoD u i k j l - twoD u i l j k := by
  linarith only [combine hz h i j k l,fifth hz h hs hjk hjl hkl i]

theorem double (hz : ‖z‖ = 1) (hu : aligned z u) (i j : Site P) :
    3 * avg u (T i * T j) = oneD u i j := by
  have h := (skew_equal hz hu hu i j).symm.trans (skew_equal_toggle hu.1 hu.1 i j)
  rw [T_adj,X_adj] at h
  rw [avg,mul_apply_eq_comp,← h]
  exact three_axes hz hu hu i j

end Bilayer.Dynamic.Flips
