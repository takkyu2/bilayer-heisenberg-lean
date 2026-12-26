module

public import Bilayer.Pole.Filter

@[expose] public section
noncomputable section
open Classical Finset Filter
open scoped ComplexConjugate Matrix BigOperators

namespace Bilayer.Pole
open Translation Response RP Bilayer.Order Bilayer.Dynamic

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
set_option maxHeartbeats 700000


theorem spectrum_nonneg (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : ℕ) (p : Mode n) : 0 ≤ spectrum u p k := by
  obtain ⟨I,hI,_,hpos,_⟩ := spectral_rule hn hg hu
  rw [← hI]
  exact hpos p (mono _) fun _ hx => pow_nonneg hx _

theorem orbit_abs (x : Addr) (p : Mode n) : |orbit x p| ≤ 1 := by
  have ht : |tau p.2 x.2| = 1 := by
    rcases p with ⟨_,_|_⟩ <;> rcases x with ⟨_,_|_⟩ <;> norm_num [tau,sublatticeSign]
  have h (a b : Coord n) : |cosC a * cosC b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul (cosC_bound a) (cosC_bound b) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  rw [orbit,abs_mul,ht,one_mul,dihedral,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
    div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (abs_add_le _ _).trans ((add_le_add (h _ _) (h _ _)).trans (by norm_num))

theorem compare_moment (hn : 0 < n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    (k : ℕ) (x : Addr) : |around u k x| ≤ around u k home := by
  rw [← orbit_mean,← orbit_mean]
  have h₀ (p : Mode n) : orbit home p = 1 := by norm_num [orbit,dihedral,home,tau]
  have h (p : Mode n) : |orbit x p * spectrum u p k| ≤ spectrum u p k := by
    have h₁ := spectrum_nonneg hn hg hu k p
    rw [abs_mul,abs_of_nonneg h₁]
    exact mul_le_of_le_one_left h₁ (orbit_abs _ _)
  simp only [h₀,one_mul]
  exact (abs_expect_le ..).trans (expect_le_expect fun p _ => h p)

theorem third_charge (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
    {x : Addr} (hx : x ∈ reachSet 3) :
    |Lin.val u (Lin.localLin 3 x)| ≤ Lin.val u Lin.r300 := by
  have h := Lin.row_val hn hg hu (k:=3) (.inr (.inr rfl)) (m:=0) (by decide) false
  rw [Lin.table300,measured] at h
  have ha : Close 4 x := by
    have hh := within hx
    simp only [Close,Pauli.Patch.Inside] at *
    omega
  rw [spot hn hg hu (k:=3) (x:=x) (.inr ⟨.inr rfl,ha⟩),h,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 96)]
  exact mul_le_mul_of_nonneg_left (compare_moment (by unfold side at hn; omega) hg hu 3 x)
    (by norm_num)

end Bilayer.Pole
