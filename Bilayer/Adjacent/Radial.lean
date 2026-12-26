module

public import Bilayer.Adjacent.Fixed
public import Bilayer.Paths.Radial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Adjacent
open Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

theorem cost_bound (hc : Compatible z u v A B C) (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hv : 0 ≤ v) (hv' : v ≤ 1/32) (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (Y : BellVec n) :
    total (column z (raised u) C Y) ≤ Cluster.cost (cost z u v A B) Y := by
  conv_lhs => rw [← sum_slab Y,map_sum]
  exact (total_sum _ _).trans (sum_le_sum fun M _ => fixed hc hn hz hz' hq hu hu' hv hv' ha hb (lies_slab M Y))

def average (z u v A B r b : ℝ) (d : ℕ) :=
  cost z u v A B d +
  4 * cost z u v (A+(1/2)*(r-b)) (B+(1/2)*b) d +
  cost z u v (A+(r-b)) (B+b) d

variable {K L g E : ℝ}

theorem integral_bound (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B+b ≤ 1) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hc : Compatible z u v A B C) :
    6 * total (integral z (raised u) C Y) ≤ Cluster.cost (average z u v A B r b) Y := by
  have hb₀ := hy.range.1
  have hrb := sub_nonneg.mpr hy.range.2
  have h₀ := cost_bound hc hn hz (by linarith) hq hu hu' hv hv' ha hb Y
  have ht := hc.control hy (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] at ht
  have h₁ := cost_bound ht hn hz (by linarith) hq hu hu' hv hv' (ha.trans (le_add_of_nonneg_right (by positivity))) (by positivity) Y
  have h₂ := cost_bound (hc.terminal hy) hn hz (by linarith) hq hu hu' hv hv' (ha.trans (le_add_of_nonneg_right (by positivity))) (by positivity) Y
  have hh := total_add (column z (raised u) C Y)
    ((4:ℂ) • column z (raised u) (C+(1/2:ℂ) • Y) Y)
  rw [total_smul,Complex.norm_ofNat] at hh
  unfold average
  rw [cost_add,cost_add,cost_scale,integral,total_smul,norm_div,norm_one,Complex.norm_ofNat,
    ← mul_assoc,show (6:ℝ)*(1/6)=1 from by norm_num,one_mul]
  exact (total_add _ _).trans (add_le_add (hh.trans
    (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (by norm_num)))) h₂)

theorem required (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B+b ≤ 1) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (hg : 0 < g)
    (hc : Compatible z u v A B C) (hx : C+Y = cumulant (scaled z n g⁻¹))
    (hr : total (residual g z C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hp : ∀ d ≤ 4, average z u v A B r b d ≤ K + L * (d:ℝ)) :
    6 * (g+4*credit (raised u))*r ≤ 6*E + K*r + L*(4*b) := by
  have he := radial hn hz (raised_nonneg hu) hg C Y hx
  have hi := (integral_bound hy hn hz hz' hq hu hu' hv hv' ha hb hc).trans (cost_linear hn Y hp)
  rw [hy.total_number_eq'] at he hi
  rw [hy.contacts_eq hn] at hi
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card (Rung n) by positivity)).mp
  linarith only [he,hr,hi]

end Bilayer.Triplet.Cluster.Adjacent
