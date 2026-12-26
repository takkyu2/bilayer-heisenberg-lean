module

public import Bilayer.Spread.Mass
public import Bilayer.Reduction.Intervals

/-! Uniform small-g estimate using localized commutator overlap. -/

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

theorem total_change :
    ∀ᶠ w in large, w.g ≤ 0.001 →
    margin Singlet.terms (unroll Singlet.result.1) (profile w) -
    margin Singlet.terms (unroll Singlet.result.1) (Bilayer.Layer.input w.u)
      ≤ 7.5 * w.g := by
  have tend : Tendsto World.L large atTop := tendsto_comap
  have o := odd_change (unroll Singlet.result.1)
  filter_upwards [tend.eventually (eventually_gt_atTop 0), o 0, o 1, o 2] with
    w hn o0 o1 o2 ht
  have e := even_change (w:=w) hn ht Singlet.terms
  have h := add_le_add (add_le_add (add_le_add (e 0) (e 1)) (e 2))
    (add_le_add (add_le_add (o0 ht) (o1 ht)) (o2 ht))
  obtain ⟨a,b,c⟩ := ev_exact
  obtain ⟨d,f,j⟩ := exact_cost
  obtain ⟨q0,q1,q2,q3,q4,q5⟩ := perturb_values
  simp only [a,b,c,d,f,j,show 2*0 = 0 from rfl,show 2*1 = 2 from rfl,
    show 2*2 = 4 from rfl,q0,q2,q4,Nat.cast_ofNat] at h
  norm_num only [Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] at h
  rw [margin,margin,← sub_div,div_le_iff₀ unit_pos]
  unfold evenPart oddPart
  rw [show (unitPrice:ℝ) = 18446744073709551616 by norm_num [unitPrice]]
  linarith only [h,w.nonneg]

theorem bill_floor (hg : 0 ≤ g) (ht : g ≤ 0.001) :
    ∀ᶠ n : ℕ in atTop, ∀ u : Bilayer.Wave (Bilayer.box n g),
       Bilayer.Ground (Bilayer.box n g) u → 0.002723 - 10.336*g ≤ Bilayer.Layer.bill u := by
  filter_upwards [from_boxes planar_bound,target_floor hg,from_boxes total_change] with
    n hp he loss u hu
  have hl := hp g u hg hu
  have hm := loss g u hg hu ht
  dsimp only [combination] at hl hm
  rw [show (Bands.Spins.scale:ℝ) = 7083549724304467820544 by norm_num [Bands.Spins.scale,unitPrice]] at hl
  rw [Bilayer.Layer.bill]
  linarith only [hl,hm,he u hu,hg,Dots.Atlas.singlet_fee]

variable {ω : Bilayer.State}

theorem positive_line (hg : 0 < g) (hω : Bilayer.Bulk g ω) :
    0.002723 - 10.336*g ≤ Bilayer.bragg ω := by
  have h := Bilayer.bragg_nonneg hω
  rcases le_total g 0.001 with he|he
  · exact (Bilayer.Layer.bulk hg (by linarith) hω (bill_floor hg.le he)).trans
      (mul_le_of_le_one_left h rate_le)
  linarith

theorem interval (hg : 0 ≤ g) (ht : g ≤ 0.0002586) (hω : Bilayer.Bulk g ω) :
    1/20000 ≤ Bilayer.bragg ω := by
  rcases hg.eq_or_lt with e|e
  · subst g
    exact le_trans (by norm_num) (Bilayer.Isolated.zero_minimum hω)
  linarith [positive_line e hω]

end XY.Square.Layers.Sheet.Spread
