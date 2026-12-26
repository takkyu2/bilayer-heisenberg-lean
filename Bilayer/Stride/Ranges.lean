module

public import Bilayer.Stride.Average

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Stride
open Interior Marker Function Translation Spin Corner Paths

open Counted
variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t G K : ℝ}


theorem three_steps (hc : Grant z u v A B f C) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    {P Q : ℝ} (hk : 2*P+Q ≤ 2*G+K)
    (h : ∀ d ≤ 2, amount z u v A B f d ≤ P + 4*credit (raised u))
    (h' : ∀ d ≤ 2, d ≠ 1 → amount z u v A B f d ≤ Q + 4*credit (raised u))
    (hm : M.card = 3) (hy : Lies M Y) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G+4*credit (raised u)) * (M.card:ℝ) * total Y := by
  have hh := (total_strip _).trans (sections hc hn hz hz' hq hu hu' hv hv' ha hb hy)
  rw [← sum_mul] at hh
  have he := hh.trans (mul_le_mul_of_nonneg_right (pay_three hm _ h h') (total_nonneg Y))
  rw [hm]
  push_cast
  linarith only [he,mul_le_mul_of_nonneg_right hk (total_nonneg Y)]

/-- The three-site estimate pays the gap once using a degree which is
    not one. The nine-site distribution starts at cardinality four. -/
theorem projected (hc : Grant z u v A B f C) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B)
    (hK : K ≤ G) {P Q : ℝ} (hk : 2*P+Q ≤ 2*G+K)
    (hs : ∀ d ≤ 1, smallPrice z u A B d ≤ K + 4*credit u)
    (hp : ∀ d ≤ 4, amount z u v A B f d ≤ shared G K d + 4*credit (raised u))
    (h : ∀ d ≤ 2, amount z u v A B f d ≤ P + 4*credit (raised u))
    (h' : ∀ d ≤ 2, d ≠ 1 → amount z u v A B f d ≤ Q + 4*credit (raised u))
    (hy : Y 0 = 0) :
    total (stripVac (column z (raised u) C Y)) + (G-K)*total Y ≤
      (G + 4*credit (raised u)) * total (number Y) := by
  refine project_sum hy ?_
  intro S hS y hY
  rcases le_or_gt S.card 2 with hm|hm
  · exact two_fixed hc.1.1.1 hn hz hu hK hs hS hm hY
  by_cases he : S.card = 3
  · exact three_steps hc hn hz hz' hq hu hu' hv hv' ha hb hk h h' he hY
  have hh := (total_strip _).trans (sections hc hn hz hz' hq hu hu' hv hv' ha hb hY)
  rw [← sum_mul] at hh
  have h₁ := shared_sum (M:=S) hn (by omega) hK _ hp
  linarith only [hh,mul_le_mul_of_nonneg_right h₁ (total_nonneg y)]

theorem sparse {g E V L D δ : ℝ} (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B+b ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (hg : 0 < g)
    (hw : singleMax z u A + r ≤ 1)
    (hc : Prepaid z u v A B r f C) (hx : C+Y = cumulant (scaled z n g⁻¹))
    (hr : total (residual g z C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hE : E + V * D < g * D) (hD : 0 < D) (he : 0 ≤ E)
    (hp : ∀ s ∈ Set.Icc 0 δ, b = s*r → ∀ d ≤ 4,
      full z u v A B r b f d ≤ 6*(V+4*credit (raised u)+L*(d-4*s))) :
    D < r → δ * r < b := by
  intro h
  have hrp := hD.trans h
  by_contra! hle
  let s := b/r
  have hs : s ∈ Set.Icc 0 δ :=
    ⟨div_nonneg hy.range.1 hrp.le,(div_le_iff₀ hrp).mpr hle⟩
  have eq : b = s*r := (div_mul_cancel₀ _ hrp.ne').symm
  have ht (d : ℕ) (hd : d ≤ 4) : full z u v A B r b f d ≤
      6*(V+4*credit (raised u)-L*(4*s))+6*L*d :=
    (hp s hs eq d hd).trans_eq (by ring)
  have h₀ := necessary hy hn hz hz' hq hu hu' hv hv' ha hb hg hw hc hx hr ht
  rw [eq] at h₀
  have hV : V < g := lt_of_mul_lt_mul_right (by linarith : V*D < g*D) hD.le
  linarith only [h₀,hE,mul_pos (sub_pos.mpr hV) (sub_pos.mpr h)]


theorem mean_le (f : ℕ → ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hw : 0 ≤ b) (hr : b ≤ r) {d : ℕ} (hd : d ≤ 4) :
    full z u v A B r b f d ≤
      Side.budget z u v A B r b f d - 6*rebateOne v d + 6*4*credit (raised u) := by
  have h := Side.average_le f hz hu hv ha hb hw hr hd
  unfold full amount
  unfold Side.full at h
  linarith only [h]

end Bilayer.Triplet.Cluster.Stride
