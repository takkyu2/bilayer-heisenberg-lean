module

public import Bilayer.Reduction.Energy
public import Bilayer.Field.Energy

/-! Bound the planar energy with the reflected trial state and a one-rung estimate. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bilayer.Order (binding rungC)

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}

theorem target_bound (w : World) (h : 0 < w.L) :
    binding w.u ≤ 2 * target w + 3/8 * w.g := by
  rw [Bilayer.Order.binding_corr h w.nonneg w.ground,target_eq]
  have ht : rungC w.u ≤ 1/4 := Bilayer.Resolution.dir_upper w.ground.1 _
  linarith only [mul_le_mul_of_nonneg_left ht w.nonneg]

theorem target_floor {g : ℝ} (hg : 0 ≤ g) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Bilayer.Wave (Bilayer.box n g),
      ∀ hu : Bilayer.Ground (Bilayer.box n g) u,
      0.33438925 - 0.1587275 * g < target ⟨n,g,u,hg,hu⟩ := by
  filter_upwards [Bilayer.Field.lower hg,eventually_gt_atTop 0] with n h hn u hu
  have hb := target_bound ⟨n,g,u,hg,hu⟩ hn
  change binding u ≤ 2 * target ⟨n,g,u,hg,hu⟩ + 3/8 * g at hb
  have hv := h u hu
  unfold Bilayer.Field.base at hv
  linarith only [hv,hb]

end XY.Square.Layers
