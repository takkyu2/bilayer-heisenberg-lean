module

public import Bilayer.Layer.Collect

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

set_option maxHeartbeats 0
set_option maxRecDepth 120000
set_option Elab.async false

def fees1 : Fees := [((1,0),2694435029332841028),
  ((0,0),4967247088788441490)]

def fees3 : Fees := [((3,0),329456563696773532),
  ((2,1),694997003151179136),
  ((2,0),334232067214903868),
  ((1,1),345329306707178308),
  ((1,0),935017539495433240),
  ((0,0),557566980350400372)]

def fees5 : Fees := [((5,0),-4593786427830268),
  ((4,1),-9298893678493592),
  ((4,0),-5133765710651616),
  ((3,2),-9170562856462264),
  ((3,1),-11072646346043264),
  ((3,0),-6462026053343072),
  ((2,2),-5604760547608772),
  ((2,1),-13317571813907968),
  ((2,0),-7236565217466396),
  ((1,1),-7277892496517824),
  ((1,0),-8139729806372124),
  ((0,0),-2958010466779843)]

def cost (s : ℕ) := price (unroll Ledger.Singlet.result.1) s

theorem check1 : collect (cost 1) (cells 1) = fees1 := by decide +kernel
theorem check3 : collect (cost 2) (cells 3) = fees3 := by decide +kernel
theorem check5 : collect (cost 3) (cells 5) = fees5 := by decide +kernel

def compressed :=
  evens Ledger.Singlet.terms ++
    (chargeRows firstRow fees1 ++ chargeRows thirdRow fees3 ++ chargeRows thinFifth fees5)

theorem compressed_val (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u) :
    Six.val u compressed = Six.val u form := by
  rw [form,Six.val_append,← folded_val hn hg hu,compressed,← check1,← check3,
    ← check5,Six.val_append]
  rfl

theorem bragg_compressed (h : 0 < g) (h' : g ≤ 4) {ω : State} (hω : Bulk g ω)
    {b : ℝ} (hf : ∀ᶠ n in atTop, ∀ u : Wave (box n g), Ground (box n g) u →
      scale * (rate * b + totalFee Ledger.Singlet.result) ≤ Six.val u compressed) :
    b ≤ bragg ω := by
  apply bragg_of_form h h' hω
  filter_upwards [hf,eventually_ge_atTop 6] with n he hn u hu
  rw [← compressed_val (n:=n) (by unfold side; omega) h.le hu]
  exact he _ hu

end Bilayer.Layer
