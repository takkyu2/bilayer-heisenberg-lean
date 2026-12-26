module

public import Bilayer.Reduction.Weak
public import Bilayer.Isolated.Zero
public import Bilayer.SpinGap

/-! Explicit small-coupling intervals, including the canonical product at zero. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}
variable {g b : ℝ} {ω : Bilayer.State}

theorem positive_line (hg : 0 < g) (hω : Bilayer.Bulk g ω) :
    0.002723 - 27.813*g ≤ Bilayer.bragg ω := by
  have h := Bilayer.bragg_nonneg hω
  rcases le_total g 0.001 with he|he
  · exact (affine_floor hg he hω).trans (mul_le_of_le_one_left h rate_le)
  linarith

theorem closed (hg : 0 ≤ g) (hb : b ≤ 27/20000) (h : b ≤ 0.002723 - 27.813*g)
    (hω : Bilayer.Bulk g ω) : b ≤ Bilayer.bragg ω := by
  rcases hg.eq_or_lt with e|e
  · subst g
    exact hb.trans (Bilayer.Isolated.zero_minimum hω)
  exact h.trans (positive_line e hω)

theorem weak_ordered (hg : 0 ≤ g) (ht : g ≤ 0.0000979) : g ∈ Bilayer.ordered := by
  refine ⟨hg,fun ω hω => lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10000000) ?_⟩
  exact closed hg (by norm_num) (by linarith) hω

theorem weak_outer (hg : 0 ≤ g) (ht : g ≤ 0.000096) (hω : Bilayer.Bulk g ω) :
    1/20000 ≤ Bilayer.bragg ω := closed hg (by norm_num) (by linarith) hω

theorem weak_middle (hg : 0 ≤ g) (ht : g ≤ 0.0000835) (hω : Bilayer.Bulk g ω) :
    1/2500 ≤ Bilayer.bragg ω := closed hg (by norm_num) (by linarith) hω

theorem weak_inner (hg : 0 ≤ g) (ht : g ≤ 0.0000619) (hω : Bilayer.Bulk g ω) :
    1/1000 ≤ Bilayer.bragg ω := closed hg (by norm_num) (by linarith) hω

theorem weak_closed (hg : 0 ≤ g) (ht : g ≤ 0.0000493) (hω : Bilayer.Bulk g ω) :
    27/20000 ≤ Bilayer.bragg ω := closed hg (by norm_num) (by linarith) hω

end Sheet
end XY.Square.Layers
