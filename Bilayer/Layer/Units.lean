module

public import Bilayer.Layer.First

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

def sign (z : Cell) : ℤ := if flag z then -1 else 1

@[simp] theorem sign_cast (z : Cell) : (sign z : ℝ) = phase z := by
  cases h : flag z <;> norm_num [sign,phase,sublatticeSign,h]

def zeroRow (z : Cell) := Lin.mul (72 * sign z) (Six.revive (Lin.localLin 0 (site z)))
def firstRow (z : Cell) := Lin.mul 576 (Six.revive (first z))
def secondRow (z : Cell) := Lin.mul (144 * sign z) (Six.revive (second (site z)))
def thirdRow (z : Cell) := Lin.mul (72 * sign z) (Six.revive (Lin.localLin 3 (site z)))
def fourthRow (z : Cell) := Lin.mul (4 * sign z) (Six.row4 (site z))
def fifthRow (z : Cell) := Lin.mul (sign z) (Six.row5 (site z))

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hg hu in
theorem zero_val (z : Cell) : Six.val u (zeroRow z) = 6912 * input u 0 z := by
  simp only [zeroRow,Six.val_mul,Six.val_revive,zeroth_row hg hu,input]
  push_cast
  rw [sign_cast]
  ring

theorem disc_close {z : Cell} (h : z ∈ disc k) (l : ℕ) (hl : k ≤ l) :
    Dynamic.Close l (site z) := by
  rw [mem_disc] at h
  simp only [XY.Square.SwapTail.count] at h
  simp only [Dynamic.Close,site,Pauli.Patch.Inside,abs_le]
  omega

include hn hg hu in
theorem first_row_val {z : Cell} (hz : z ∈ disc 1) :
    Six.val u (firstRow z) = 6912 * input u 1 z := by
  rw [firstRow,Six.val_mul,Six.val_revive,first_val hn hg hu hz]
  push_cast
  ring

include hn hg hu in
theorem second_row_val {z : Cell} (hz : Close 8 (site z)) :
    Six.val u (secondRow z) = 6912 * input u 2 z := by
  rw [secondRow,Six.val_mul,Six.val_revive,second_val hn hg hu hz,input]
  push_cast
  rw [sign_cast]
  ring

include hn hg hu in
theorem third_row_val {z : Cell} (hz : z ∈ disc 3) :
    Six.val u (thirdRow z) = 6912 * input u 3 z := by
  rw [thirdRow,Six.val_mul,Six.val_revive,spot hn hg hu (k:=3) (x:=site z)
    (.inr ⟨.inr rfl,disc_close hz 4 (by decide)⟩),input]
  push_cast
  rw [sign_cast]
  ring

include hn hg hu in
theorem fourth_row_val {z : Cell} (hz : Close 4 (site z)) :
    Six.val u (fourthRow z) = 6912 * input u 4 z := by
  rw [fourthRow,Six.val_mul,Six.around_four_at hn hg hu hz,input]
  push_cast
  rw [sign_cast]
  ring

include hn hg hu in
theorem fifth_row_val {z : Cell} (hz : z ∈ disc 5) :
    Six.val u (fifthRow z) = 6912 * input u 5 z := by
  rw [fifthRow,Six.val_mul,Six.row5_val hn hg hu (disc_close hz 6 (by decide)),sign_cast,input]
  ring

end Bilayer.Layer
