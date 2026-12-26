module

public import Bilayer.Weighted.Sloped

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Weighted
open Function Translation Compact


/-! # The barrier follows the inverse coupling all the way to zero -/

def startRate (k : ℕ) : List (ℕ × ℕ) := [(1,12),(2,288),(3,k)]

theorem rate_as_poly (k : ℕ) (w : ℝ) :
    rate (startRate k) w = (48*w)+(48*w)^2/2+(k:ℝ)/27648*(48*w)^3 := by
  simp [rate,startRate]
  ring

theorem rate_lip {k : ℕ} (hk : k ≤ 27648) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/(48*4)) :
    rate (startRate k) y - rate (startRate k) x ≤ 2*(48*y-48*x) := by
  rw [rate_as_poly,rate_as_poly]
  have hk' : (k:ℝ)/27648 ≤ 1 := by
    have : (k:ℝ) ≤ 27648 := by exact_mod_cast hk
    linarith
  have hc : 0 ≤ 48*y-48*x := by linarith
  suffices 1+(48*y+48*x)/2+(k:ℝ)/27648*((48*y)^2+48*y*(48*x)+(48*x)^2) ≤ 2 by
    convert mul_le_mul_of_nonneg_right this hc using 1
    ring
  have h₁ : 48*x ≤ 1/4 := by linarith
  have h₂ : 48*y ≤ 1/4 := by linarith
  have h₃ : 0 ≤ 48*x := by linarith
  have h₄ : 0 ≤ 48*y := by linarith
  have hb := mul_le_mul_of_nonneg_right hk' (by positivity :
    0 ≤ (48*y)^2+48*y*(48*x)+(48*x)^2)
  nlinarith only [h₁,h₂,h₃,h₄,hb,mul_le_mul h₂ h₁ h₃ (by norm_num)]

theorem start_barrier {k : ℕ} (hk : k ≤ 27648) {U G M : ℝ}
    (hg : 4 ≤ G) (hm : M ∈ Set.Icc (0:ℝ) 8)
    (w : ℝ) (hw : w ∈ Set.Ioc (0:ℝ) (1/(48*G))) :
    G-M*(U-rate (startRate k) (1/(48*G)))+M*(U-rate (startRate k) w) ≤ (48*w)⁻¹ := by
  have hw₀ := hw.1
  have hg₀ : 0 < G := by linarith
  have hx := rate_lip hk hw.1.le hw.2 (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have h₁ : 48*(1/(48*G)) = 1/G := by field_simp
  rw [h₁] at hx
  have hy : 0 ≤ 1/G-48*w := sub_nonneg.mpr (by rw [← h₁]; linarith [hw.2])
  have hz : G ≤ (48*w)⁻¹ := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < 48*w)
      (by linarith : 48*w ≤ 1/G)
    simpa [one_div] using h
  have hid : (48*w)⁻¹-G = G*(48*w)⁻¹*(1/G-48*w) := by field_simp
  have hmul := mul_le_mul_of_nonneg_right
    (show 8*2 ≤ G*(48*w)⁻¹ by nlinarith only [hg,hz]) hy
  linarith only [hid,hmul,mul_le_mul_of_nonneg_left hx hm.1,
    mul_le_mul_of_nonneg_right hm.2 (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hy)]

end Bilayer.Triplet.Cluster.Diagram.Weighted
