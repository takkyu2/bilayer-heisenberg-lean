module

public import Bilayer.Cluster.Profile

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster
open Function

open Translation

variable {n : ℕ} {z u A B : ℝ} {i j : Rung n} {M : Finset (Rung n)}

/-! # A radial bound with a linear dividend for each occupied neighbour -/

def blend (z u A B r b : ℝ) (d : ℕ) :=
  price z u A B d +
  4 * price z u (A+(1/2)*(r-b)) (B+(1/2)*b) d +
  price z u (A+(r-b)) (B+b) d

variable {C Y : BellVec n} {r b K L g E : ℝ}

theorem Profile.integral_le (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : Control z u A B C) :
    6 * total (integral z u C Y) ≤ cost (blend z u A B r b) Y := by
  have hb₀ := hy.range.1
  have hrb := sub_nonneg.mpr hy.range.2
  have h₀ := hc.cost_le hn hz hu ha hb Y
  have ht := hy.control hc (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at ht
  have h₁ := ht.cost_le hn hz hu (by positivity) (by positivity) Y
  have h₂ := (hy.terminal hc).cost_le hn hz hu (by positivity) (by positivity) Y
  have hh := total_add (column z u C Y)
    ((4:ℂ) • column z u (C+(1/2:ℂ) • Y) Y)
  rw [total_smul,Complex.norm_ofNat] at hh
  unfold blend
  rw [cost_add,cost_add,cost_scale,integral,total_smul,norm_div,norm_one,Complex.norm_ofNat,
    ← mul_assoc,show (6:ℝ)*(1/6)=1 from by norm_num,one_mul]
  exact (total_add _ _).trans (add_le_add (hh.trans
    (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (by norm_num)))) h₂)

theorem necessary (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : 0 < g)
    (hc : Control z u A B C) (hx : C+Y = cumulant (scaled z n g⁻¹))
    (hr : total (residual g z C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hp : ∀ d ≤ 4, blend z u A B r b d ≤ K + L * (d:ℝ)) :
    6 * (g+4*credit u)*r ≤ 6*E + K*r + L*(4*b) := by
  have he := radial hn hz hu hg C Y hx
  have hi := (hy.integral_le hn hz hu ha hb hc).trans (cost_linear hn Y hp)
  rw [hy.total_number_eq'] at he hi
  rw [hy.contacts_eq hn] at hi
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card (Rung n) by positivity)).mp
  linarith only [he,hr,hi]

theorem column_of_profile (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hu : 0 ≤ u) (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : 0 < g)
    (hc : Control z u A B C) (hx : C+Y = cumulant (scaled z n g⁻¹))
    (hp : ∀ d ≤ 4, price z u (A+(r-b)) (B+b) d ≤ K+4*credit u)
    {X : Wave (box n g)} (hX : Ground (box n g) X) :
    RayleighGap (box n g) X (g-K) := by
  have hb₀ := hy.range.1
  have hrb := sub_nonneg.mpr hy.range.2
  apply gap_of_column hn hz hu hg _ hX
  rw [← hx]
  exact (hy.terminal hc).column_le hn hz hu (by positivity) (by positivity) hp

end Bilayer.Triplet.Cluster
