module

public import Bilayer.Interior.Fixed
public import Bilayer.Exchange.Better

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior
open Marker Marker.Exchange Function Translation Spin Corner Paths


variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

theorem tightened (hc : Grant z u v A B f C) (hn : 0 < n) (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4)
    (hv : 0 ≤ v) (hv' : v ≤ 1/32) (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (Y : BellVec n) :
    total (column z (raised u) C Y) ≤ Cluster.cost (Interior.rate z u v A B f) Y := by
  conv_lhs => rw [← sum_slab Y,map_sum]
  exact (total_sum _ _).trans (sum_le_sum fun M _ => occupied hc hn hz hz' hq hu hu' hv hv' ha hb (lies_slab M Y))

def mean (z u v A B r b : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  Interior.rate z u v A B (reward z u A B r 0 0 f) d +
  4 * Interior.rate z u v (A+(1/2)*(r-b)) (B+(1/2)*b) (reward z u A B r ((1/2)*r) ((1/2)*b) f) d +
  Interior.rate z u v (A+(r-b)) (B+b) (reward z u A B r r b f) d

variable {K L g E : ℝ}

theorem area (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B+b ≤ 1) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hy' : singleMax z u A + r ≤ 1)
    (hc : Prepaid z u v A B r f C) :
    6 * total (integral z (raised u) C Y) ≤ Cluster.cost (mean z u v A B r b f) Y := by
  have hb₀ := hy.range.1
  have hrb := sub_nonneg.mpr hy.range.2
  have hw : z^2 ≤ 1/2 := by linarith
  have h₀ := tightened (Exchange.zero hc hy hn hz hw hu hu' hy') hn hz (by linarith) hq hu hu' hv hv' ha hb Y
  have ht := Exchange.half hc hy hn hz hw hu hu' hy'
  have h₁ := tightened ht hn hz (by linarith) hq hu hu' hv hv' (ha.trans (le_add_of_nonneg_right (by positivity))) (by positivity) Y
  have h₂ := tightened (Exchange.terminal hc hy hn hz hw hu hu' hy') hn hz (by linarith) hq hu hu' hv hv' (ha.trans (le_add_of_nonneg_right (by positivity))) (by positivity) Y
  have hh := total_add (column z (raised u) C Y)
    ((4:ℂ) • column z (raised u) (C+(1/2:ℂ) • Y) Y)
  rw [total_smul,Complex.norm_ofNat] at hh
  unfold mean
  rw [cost_add,cost_add,cost_scale,integral,total_smul,norm_div,norm_one,Complex.norm_ofNat,
    ← mul_assoc,show (6:ℝ)*(1/6)=1 from by norm_num,one_mul]
  exact (total_add _ _).trans (add_le_add (hh.trans
    (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (by norm_num)))) h₂)

theorem need (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B+b ≤ 1) (hq : 2/9 ≤ q z) (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32) (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (hg : 0 < g)
    (hy' : singleMax z u A + r ≤ 1)
    (hc : Prepaid z u v A B r f C) (hx : C+Y = cumulant (scaled z n g⁻¹))
    (hr : total (residual g z C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hp : ∀ d ≤ 4, mean z u v A B r b f d ≤ K + L * (d:ℝ)) :
    6 * (g+4*credit (raised u))*r ≤ 6*E + K*r + L*(4*b) := by
  have he := radial hn hz (raised_nonneg hu) hg C Y hx
  have hi := (area hy hn hz hz' hq hu hu' hv hv' ha hb hy' hc).trans (cost_linear hn Y hp)
  rw [hy.total_number_eq'] at he hi
  rw [hy.contacts_eq hn] at hi
  apply (mul_le_mul_iff_right₀ (show (0:ℝ) < Fintype.card (Rung n) by positivity)).mp
  linarith only [he,hr,hi]


end Bilayer.Triplet.Cluster.Interior
