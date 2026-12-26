module

public import Bilayer.Adjacent.Trim
public import Bilayer.Paths.Fee

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

/-! # A price reduction on a free edge -/

def saving (z y : ℝ) := 817/1000 + y/(3*q z)

def freeGain (z u A B : ℝ) (d : ℕ) :=
  if d = 0 then 0 else saving z (singleMax z u A) * B

theorem trade_open (hz : 0 < z) (hz' : z^2 ≤ 1/2)
    {x y a h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h) (hs : x+h ≤ a) (hb : h ≤ B) :
    openRate z u x y h (dropPair z x y h) + saving z y * B ≤
      openRate z u a y B (dropPair z a y B) := by
  have hq := q_pos hz
  have hq' : q z ≤ 1/2 := by
    unfold q
    rw [div_le_iff₀ (by positivity : 0 < Real.sqrt 3)]
    linarith [show (1:ℝ) ≤ Real.sqrt 3 by norm_num]
  have h₁ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hs)
    (show 0 ≤ 817/1000+y/(3*q z) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hb)
    (show 0 ≤ 1/(2*q z)-817/1000+y/(3*q z) from add_nonneg
      (sub_nonneg.mpr (by rw [le_div_iff₀ (by positivity : 0 < 2*q z)]; linarith)) (by positivity))
  have h₃ := mul_le_mul_of_nonneg_left
    (show 0 ≤ a-x by linarith)
    (show 0 ≤ y^2/(3*q z) by positivity)
  simp only [mul_zero] at h₁ h₂ h₃
  apply sub_nonneg.mp
  exact (add_nonneg (add_nonneg h₁ h₂) h₃).trans_eq (by
    unfold openRate dropPair loadPair saving
    field_simp
    ring)

end Bilayer.Triplet.Cluster.Adjacent
