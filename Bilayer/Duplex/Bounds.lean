module

public import Bilayer.Duplex.Relocate
public import XXZ.AtlasDebit

/-! L¹ bounds for the dense residual and the sparse coefficients. The low bit identifies the sheet encoding. -/
@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers.Both
open Finset Matrix Pulse.Axis Pulse.Iso
open Bilayer.Pole (Vertex)
set_option maxHeartbeats 1500000


open Dots (Index TableSum normSum)
open Dots.Atlas (page Slice span rates bill sumNat)
variable {w : World} {j n : ℕ} {D : Index}

def unmarked (D : Index) : Index := fun i => D i / 2

theorem marked_bound (D : Index) (w : World) (i) :
    |value D w i| ≤ 3^(unmarked D i%16) := by
  simpa only [value,readPairs,Dots.carry,List.length_map,Dots.unpack,Dots.endpoint_length,
    unmarked] using moment_bound w (readPairs (D i))

theorem weighted_bound (D : Index) (w : World) (i) (x : ℤ) :
    |(x:ℝ)*value D w i| ≤ ((x.natAbs*3^(unmarked D i%16):ℕ):ℝ) := by
  push_cast
  rw [abs_mul,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  exact mul_le_mul_of_nonneg_left (marked_bound ..) (abs_nonneg _)

namespace Atlas

theorem bound (D : Index) (f) (n : ℕ) (w) :
    ∃ z, Dots.Means (value D w) (TableSum f n) z ∧ z ≤ normSum (unmarked D) f n := by
  induction n with
  | zero => exact ⟨0,Dots.means_blank,by simp [normSum]⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := ih
    refine ⟨_,(Dots.means_mono n (f n)).add hv,?_⟩
    rw [normSum,Nat.add_eq,Nat.cast_add]
    exact add_le_add ((le_abs_self _).trans (weighted_bound ..)) he

theorem bill_bound {r : ℕ → ℤ} {f : Index}
    (h : Dots.Verified (rates (unmarked D) r f) 0 n) (w : World) :
    ∃ x, Amount D n (bill r) w x ∧ x ≤ sumNat f n := by
  have hr (k) := bound (page D k) (fun i => r (512*k+i)) 512 w
  choose y hy hz using hr
  refine ⟨_,⟨y,fun k _ => hy k,rfl⟩,?_⟩
  rw [Dots.Atlas.sumNat_eq]
  refine sum_le_sum fun k hk => (hz k).trans ?_
  exact Nat.cast_le.mpr (Nat.ble_eq.mp (h k (Nat.zero_le _) (by simpa using mem_range.mp hk)))

end Atlas

namespace Sheet

def lineNorm (D : Index) (s : Slice) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let i := Nat.add (s.offset k) j
    Nat.add (Nat.mul (s.terms i).natAbs
      (Nat.pow 3 (unmarked (page D k) (Nat.land (s.labels i) 511)%16))) (lineNorm D s k j)

def weight (D : Index) (n : ℕ) (s : Slice) :=
  sumNat (fun k => lineNorm D s k (span s k)) n

theorem line_bound (D s w k j) :
    |Atlas.subtotal D s w k j| ≤ (lineNorm D s k j:ℝ) := by
  induction j with
  | zero => simp [Atlas.subtotal,lineNorm]
  | succ j ih =>
    rw [Atlas.subtotal,lineNorm]
    simp only [Nat.add_eq,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (weighted_bound ..) ih)

theorem weight_bound (D n w s) :
    |collected D n w s| ≤ (weight D n s:ℝ) := by
  rw [collected,weight,Dots.Atlas.sumNat_eq]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => line_bound ..)

end Sheet
end XY.Square.Layers.Both
