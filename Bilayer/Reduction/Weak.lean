module

public import Bilayer.Reduction.Compare
public import Bilayer.Reduction.Account
public import Bilayer.Reduction.Floor
public import Bilayer.Layer.Limit
public import XXZ.AtlasEnergy

/-! An explicit small-coupling lower bound in every thermodynamic accumulation state. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Bands Bands.Ledger Bands.Spins Bands.Factor
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n : ℕ}


theorem rate_le : Bilayer.Layer.rate ≤ 1 := by
  rw [Bilayer.Layer.rate,strength_eq,div_le_iff₀ unit_pos,one_mul]
  exact_mod_cast (by decide +kernel : origin Ledger.Singlet.coefficients ≤ (unitPrice:ℤ))

theorem bill_floor {g : ℝ} (hg : 0 ≤ g) (ht : g ≤ 0.001) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Bilayer.Wave (Bilayer.box n g),
       Bilayer.Ground (Bilayer.box n g) u → 0.002723 - 27.813*g ≤ Bilayer.Layer.bill u := by
  filter_upwards [from_boxes planar_bound,target_floor hg,eventually_gt_atTop 0] with
    n hp he hn u hu
  have hl := hp g u hg hu
  have hm := total_change (w:=⟨n,g,u,hg,hu⟩) hn ht
  dsimp only [combination] at hl hm
  rw [show (Bands.Spins.scale:ℝ) = 7083549724304467820544 by norm_num [Bands.Spins.scale,unitPrice]] at hl
  rw [Bilayer.Layer.bill]
  linarith only [hl,hm,he u hu,hg,Dots.Atlas.singlet_fee]

theorem affine_floor {g : ℝ} (hg : 0 < g) (ht : g ≤ 0.001)
    {ω : Bilayer.State} (hω : Bilayer.Bulk g ω) :
    0.002723 - 27.813*g ≤ Bilayer.Layer.rate * Bilayer.bragg ω :=
  Bilayer.Layer.bulk hg (by linarith) hω (bill_floor hg.le ht)

end Sheet
end XY.Square.Layers
