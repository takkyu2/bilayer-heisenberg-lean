module

public import Bilayer.Remesh.All
public import XXZ.Tiled.SingletBounds
public import XXZ.TraceJoin

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open XY.Square.Bands XY.Square.Bands.Ledger

namespace Bilayer.Remesh

variable {x y u v d : ℝ} {n m : ℕ} {w : Law} {M : Moments}

open XY.Square.Bands.Spins

theorem singlet : AllSizes Ledger.Singlet.coefficients Ledger.Singlet.result :=
  all_sizes (by decide : 0 < Bank) Ledger.Singlet.screen_bound Ledger.Singlet.bound

theorem singlet_grid (t : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ M F, Eligible M →
      OnGrid n (screen (program Ledger.Singlet.coefficients)) M 1 F →
      area n F ≤ 4*(n:ℝ)^2 * (finalBill Ledger.Singlet.result M 1 + t) :=
  singlet t ht

/-- The integrated frequency inequality, with the ordinary grid normalization,
for the same rounded odd coefficients as the spatial certificate. -/
theorem grid_margin {N : ℕ} {C D : Chart} {r : Ledger.Note} (hN : 0 < N)
    (hC : Reachable C) (hP : Pays N (program C) (finalBill r))
    (t : ℝ) (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, ∀ M F, Eligible M →
      OnGrid n (screen (program C)) M 1 F →
      margin D (unroll r.1) M - totalFee r - t ≤
        evenPart D M / Factor.unitPrice - area n F / (4*(n:ℝ)^2) := by
  filter_upwards [all_sizes hN hC hP t ht,eventually_gt_atTop 0] with n h hn M F he hf
  have hp : area n F / (4*(n:ℝ)^2) ≤ finalBill r M 1 + t := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact h M F he hf
  linarith only [hp,margin_le r he D]

end Bilayer.Remesh
