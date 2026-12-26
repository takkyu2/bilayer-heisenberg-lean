module

public import Bilayer.Layer.Quoted
public import Bilayer.Six.Orbit

@[expose] public section
noncomputable section
open Classical Filter Topology Finset
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Layer
open Translation Response Bilayer.Order Bilayer.Dynamic Pole
open XY.Square.Bands hiding basis

variable {n k : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {I : Mode n → Rule}
set_option maxHeartbeats 620000

open XY.Square.Bands.Ledger XY.Square.Bands.Spins

def orbitFifth (z : Cell) : Lin :=
  Lin.mul (sign z) (Six.orbit5 (site z))

def reduced :=
  evens Ledger.Singlet.terms ++
    (chargeRows firstRow fees1 ++ chargeRows thirdRow fees3 ++ chargeRows orbitFifth fees5)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem origin_sizes :
    Fourth.tree.length = 90 ∧ (Six.leftArms home).length = 19 ∧
    (Six.rightArms home).length = 77 := by decide +kernel

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn hg hu in
theorem orbit_fifth_val {z : Cell} (hz : z ∈ disc 5) :
    Six.val u (orbitFifth z) = 6912 * input u 5 z := by
  rw [orbitFifth,Six.val_mul,sign_cast,Six.orbit5_val hn hg hu
    (disc_close hz 6 (by decide)),input]
  ring

include hn hg hu in
theorem reduced_val :
    Six.val u reduced = scale * (bill u + totalFee Ledger.Singlet.result) := by
  have h : Six.val u (chargeRows orbitFifth fees5) = Six.val u (chargeRows thinFifth fees5) := by
    rw [← check5]
    let T := unroll Ledger.Singlet.result.1
    exact (orbitRows_val hn hg hu orbitFifth T 3 5 (fun _ => orbit_fifth_val hn hg hu)).trans
      (orbitRows_val hn hg hu thinFifth T 3 5 (fun _ => thinFifth_val hn hg hu)).symm
  rw [← form_val hn hg hu,← compressed_val hn hg hu,reduced,compressed]
  simp only [Six.val_append,h]

theorem bragg_reduced (h : 0 < g) (h' : g ≤ 4) {ω : State} (hω : Bulk g ω)
    {b : ℝ} (hf : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      scale * (rate * b + totalFee Ledger.Singlet.result) ≤ Six.val u reduced) :
    b ≤ bragg ω := by
  apply bragg_of_form h h' hω
  filter_upwards [hf,eventually_ge_atTop 6] with n he hn u hu
  have hl : 12 < side n := by unfold side; omega
  rw [form_val hl h.le hu,← reduced_val hl h.le hu]
  exact he _ hu

end Bilayer.Layer
