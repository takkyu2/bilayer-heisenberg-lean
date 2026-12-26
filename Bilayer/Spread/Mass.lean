module

public import Bilayer.Spread.Refine

/-! Weight the overlap bound over the actual odd spectral prices. -/

@[expose] public section
noncomputable section
open Classical Filter Topology Finset Matrix
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Sheet.Spread
open Bilayer (Rung)
open Bilayer.Pole (Vertex Bond operator amount firstSite lastSite)
open Bilayer.Layer (startOf)
open Dots (Dye)
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 900000
variable {w : World} {n m k l : ℕ} {g R : ℝ}
variable {A B : Op (Vertex n)} {S : Finset (Vertex n)}


open Bands Bands.Ledger Bands.Spins Bands.Factor

def cost (T : Chart) (k : ℕ) :=
  Dots.total (cells (2*k+1)) fun z => (Bands.Spins.price T (k+1) z).natAbs * actual k z

theorem cost_eq (T : Chart) (k : ℕ) :
    (cost T k:ℝ) = ∑ z ∈ disc (2*k+1),
      |(Bands.Spins.price T (k+1) z:ℝ)| * (actual k z:ℝ) := by
  rw [cost,Dots.total,← List.sum_toFinset _ (cell_ok _),cell_mem]
  simp only [Nat.cast_sum,Nat.cast_mul,abs_cast]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem exact_cost :
    cost (unroll Singlet.result.1) 0 = 4967247088788441490000 ∧
    cost (unroll Singlet.result.1) 1 = 128078614843437007563938232000 ∧
    cost (unroll Singlet.result.1) 2 = 279905864820998330909007653438020000 := by
  decide +kernel

theorem odd_change (T : Chart) (k : ℕ) :
    ∀ᶠ w in large, w.g ≤ 0.001 →
      oddSum T (profile w) (k+1) (2*k+1) - oddSum T (Bilayer.Layer.input w.u) (k+1) (2*k+1) ≤
        (cost T k:ℝ) / 1000^(2*k+1) * w.g / 4 := by
  have hm : ∀ᶠ w in large, ∀ z ∈ disc (2*k+1), w.g ≤ 0.001 →
      |profile w (2*k+1) z - Bilayer.Layer.input w.u (2*k+1) z| ≤
      (actual k z:ℝ) / 1000^(2*k+1) * w.g / 4 :=
    (eventually_all_finset _).mpr (fun z _ => profile_both k z)
  filter_upwards [hm] with w hw ht
  rw [cost_eq,oddSum,oddSum,← sum_sub_distrib,sum_div,sum_mul,sum_div]
  apply sum_le_sum
  intro z hz
  rw [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hw z hz ht) (abs_nonneg _)).trans (le_of_eq (by ring))

end XY.Square.Layers.Sheet.Spread
