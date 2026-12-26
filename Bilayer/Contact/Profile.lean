module

public import Bilayer.Marker.Slope

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function Translation Spin Corner Paths

open Counted
variable {f : ℕ → ℝ}
variable {n : ℕ} {i j k : Rung n} {M : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t G K : ℝ}


theorem Prepaid.shrink {R : ℝ} (hc : Prepaid z u v A B R f C)
    (hz : 0 < z) (hb : 0 ≤ B) (hr : r ≤ R) :
    Prepaid z u v A B r f C := by
  refine ⟨hc.1,fun i j hj => ⟨(hc.2 i j hj).1,?_⟩⟩
  intro S hs
  have h := (hc.2 i j hj).2 S hs
  have hq := q_pos hz
  dsimp only at h ⊢
  apply h.trans
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sub_le_sub (sub_le_sub (sub_le_sub le_rfl ?_) le_rfl) le_rfl
  unfold Adjacent.freeGain Adjacent.saving singleMax
  split
  · exact le_rfl
  gcongr

/-- A second radial test, this time only along directions with few
    occupied neighbours. Neither t nor the direction is varied. -/
theorem sparse_exclusion {g E V L D δ : ℝ} (hy : Profile Y r b) (hn : 0 < n)
    (hz : 0 < z) (hz' : 2*z^2+B+b ≤ 1) (hq : 2/9 ≤ q z)
    (hu : 0 ≤ u) (hu' : u ≤ 1/4) (hv : 0 ≤ v) (hv' : v ≤ 1/32)
    (ha : 18*stake z v ≤ A) (hb : 0 ≤ B) (hg : 0 < g)
    (hc : Prepaid z u v A B r f C) (hx : C+Y = cumulant (scaled z n g⁻¹))
    (hr : total (residual g z C) ≤ (Fintype.card (Rung n) : ℝ) * E)
    (hE : E + V * D < g * D) (hD : 0 < D) (he : 0 ≤ E)
    (hp : ∀ s ∈ Set.Icc 0 δ, b = s*r → ∀ d ≤ 4,
      average z u v A B r b f d ≤ 6*(V+4*credit (raised u)+L*(d-4*s))) :
    D < r → δ * r < b := by
  intro h
  have hrp := hD.trans h
  by_contra! hle
  let s := b/r
  have hs : s ∈ Set.Icc 0 δ :=
    ⟨div_nonneg hy.range.1 hrp.le,(div_le_iff₀ hrp).mpr hle⟩
  have eq : b = s*r := (div_mul_cancel₀ _ hrp.ne').symm
  have ht (d : ℕ) (hd : d ≤ 4) : average z u v A B r b f d ≤
      6*(V+4*credit (raised u)-L*(4*s))+6*L*d :=
    (hp s hs eq d hd).trans_eq (by ring)
  have h₀ := required hy hn hz hz' hq hu hu' hv hv' ha hb hg hc hx hr ht
  rw [eq] at h₀
  have hV : V < g := lt_of_mul_lt_mul_right (by linarith : V*D < g*D) hD.le
  linarith only [h₀,hE,mul_pos (sub_pos.mpr hV) (sub_pos.mpr h)]

end Bilayer.Triplet.Cluster.Marker
