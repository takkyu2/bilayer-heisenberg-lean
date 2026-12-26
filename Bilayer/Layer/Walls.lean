module

public import Bilayer.Layer.Characters
public import Bilayer.Layer.Units
public import Bilayer.Flips.Extend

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

/-! Integer rows for the reflection planes.  A row with current = true
measures moment 2 and therefore uses the minus sign.  Both orthogonal
layer characters and both tangential parities are allowed. -/

def scalarRow (current : Bool) (a : Addr) : Lin :=
  if current then Lin.mul 2 (second a) else Lin.localLin 0 a

def channelRow (current s : Bool) (z : Cell) : Lin :=
  Lin.mul (sign z) (scalarRow current (site z) ++
    Lin.mul (if s then 1 else -1) (scalarRow current (crossSite z)))

def wallRow (current s b : Bool) (i j : CellIndex) : Lin :=
  let x : ℤ := 1 + 2*(current.toNat:ℤ) + i.1 + j.1
  Lin.mul (if current then -1 else 1)
    (channelRow current s (x,(i.2:ℤ)-j.2) ++
      Lin.mul (if b then -1 else 1) (channelRow current s (x,(i.2:ℤ)+j.2)))

def nearWall (current : Bool) (v : CellIndex) : Bool :=
  decide (current.toNat + v.1 ≤ 3 ∧ v.2 ≤ 4)

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)

include hn hg hu in
theorem scalar_val (current : Bool) {a : Addr} (ha : Close 8 a) :
    Lin.val u (scalarRow current a) = 96 * around u (2*current.toNat) a := by
  cases current
  · exact zeroth_row hg hu a
  change Lin.val u (Lin.mul 2 (second a)) = 96 * around u 2 a
  rw [Lin.val_mul,second_val hn hg hu ha]
  push_cast
  ring

include hn hg hu in
theorem channel_val (current s : Bool) {z : Cell} (hz : Pauli.Patch.Inside 8 z) :
    Lin.val u (channelRow current s z) = 96 * branchInput u (2*current.toNat) s z := by
  have h₁ : Close 8 (site z) := hz
  have h₂ : Close 8 (crossSite z) := hz
  rw [channelRow,Lin.val_mul,Lin.val_append,Lin.val_mul,scalar_val hn hg hu current h₁,
      scalar_val hn hg hu current h₂,sign_cast,branchInput,crossInput,input]
  cases s <;> norm_num [sublatticeSign] <;> ring

include hn hg hu in
theorem wall_val (current s b : Bool) {i j : CellIndex}
    (hi : nearWall current i) (hj : nearWall current j) :
    Lin.val u (wallRow current s b i j) =
      192 * (-1:ℝ)^current.toNat *
        stripe current.toNat b (branchInput u (2*current.toNat) s) i j := by
  let x : ℤ := 1 + 2*(current.toNat:ℤ) + i.1 + j.1
  simp only [nearWall,decide_eq_true_eq] at hi hj
  have h₁ : Pauli.Patch.Inside 8 (x,(i.2:ℤ)-j.2) := by
    simp only [Pauli.Patch.Inside,abs_le,x]
    omega
  have h₂ : Pauli.Patch.Inside 8 (x,(i.2:ℤ)+j.2) := by
    simp only [Pauli.Patch.Inside,abs_le,x]
    omega
  have hsign : ((if current then -1 else 1 : ℤ):ℝ) = (-1:ℝ)^current.toNat := by
    cases current <;> norm_num
  have hb : ((if b then -1 else 1 : ℤ):ℝ) = XY.Square.Bands.phase b := by
    cases b <;> norm_num [XY.Square.Bands.phase]
  dsimp only [x] at h₁ h₂
  simp only [wallRow,Lin.val_mul,Lin.val_append,hsign,hb,channel_val hn hg hu current s h₁,
    channel_val hn hg hu current s h₂,stripe]
  ring

end Bilayer.Layer
