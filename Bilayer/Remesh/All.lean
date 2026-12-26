module

public import Bilayer.Remesh.Limit

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

/-- Unit inverse budget on every sufficiently fine grid. The mesh size
need not be a multiple of the denominator used in the certified quadrature. -/
def AllSizes (C : Chart) (r : Ledger.Note) :=
  ∀ t : ℝ, 0 < t → ∀ᶠ n : ℕ in atTop, ∀ M F, Eligible M →
    OnGrid n (screen (program C)) M 1 F →
    area n F ≤ 4*(n:ℝ)^2 * (finalBill r M 1 + t)

theorem tolerance {B H t : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/2 ∧ 2*d*costAll B H ≤ t := by
  have hp := costAll_pos hB hH
  refine ⟨min (1/2) (t/(2*costAll B H)),lt_min (by norm_num) (by positivity),
    min_le_left _ _,?_⟩
  rw [mul_comm (2:ℝ),mul_assoc]
  exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

theorem all_sizes {N : ℕ} {C : Chart} {r : Ledger.Note} (hN : 0 < N)
    (hC : Reachable C) (hP : Pays N (program C) (finalBill r)) : AllSizes C r := by
  intro t ht
  obtain ⟨B,hB,hb⟩ := bill_abs r
  obtain ⟨d,hd,hd',hdt⟩ := tolerance hB (overhead_pos C).le ht
  have hv := (fraction_limit hN).eventually (le_mem_nhds (by linarith : 1-d/8 < 1))
  filter_upwards [eventually_ge_atTop N,hv,
    ratio_allowance (K:=totalSlope) hN (show 0 < d/1000 by positivity),
    ratio_allowance (K:=bound C) hN hd, (cofinal hN).eventually (hP d hd)]
    with n hn hu hs hc hM M F he hf
  obtain ⟨hm,hmn,_⟩ := floor_bounds hN hn
  have hn' := hm.trans_le hmn
  change 1-d/8 ≤ (coarse N n:ℝ)/n at hu
  obtain ⟨G,hG,hf'⟩ := transfer he hf hm hmn hd hd' hu hs hc
  have hh := hM _ 1 G (eligible_interp hd.le (by linarith) he) (by norm_num) hG
  rw [bill_interp] at hh
  have h₁ := exterior hC hf hmn (by linarith)
  have h₂ := within hf' hd.le hn'
  exact balance (Nat.cast_nonneg _) (Nat.cast_le.mpr hmn) hd hd' ht (overhead_pos C).le
    hB (hb M he) (le_trans (le_abs_self _) (hb _ eligible_anchor)) (lost_area hn' hd hu)
    h₁ h₂ hh hdt

end Bilayer.Remesh
