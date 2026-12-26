module

public import Bilayer.Reduction.Query
public import XXZ.TraceEven

/-! TraceEven on layer zero. The input and all finite combinatorial tests are shared. -/

@[expose] public section
noncomputable section
open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Layers
open Finset Matrix
open Bilayer.Pole (Vertex)
open Instrument Pulse.Axis Momentum Bands
open Bands.Ledger Bands.Factor
namespace Sheet

set_option maxHeartbeats 800000
variable {w : World} {n m : ℕ}

variable {D : Dots.Index} {l : List Bands.Spins.Term} {u v : ℕ} {C : Chart}

def profile (w : World) : Moments := fun n z => label n z w / (12*2^n)

theorem profile_sym (w : World) (n : ℕ) (z : Cell) : profile w n (rep z) = profile w n z := by
  rw [profile,profile,label_sym]

theorem Covers.unit (h : Covers D l) (hn : n ≤ 5) (z : Cell) (c : ℤ) :
    Comes D (Bands.Spins.purchase l n z (c * 2^(5-n))) (fun w => 384 * ((c:ℝ) * profile w n z)) := by
  filter_upwards [h.buy n z (c * 2^(5-n))] with w hw
  rw [profile]
  have he : (2:ℝ)^(5-n)*2^n = 32 := by rw [← pow_add,Nat.sub_add_cancel hn]; norm_num
  convert hw using 1
  push_cast
  field_simp
  linear_combination -12 * (c:ℝ) * label n z w * he

theorem Covers.even (h : Covers D l) (C : Chart) (k : ℕ) (hk : k ≤ 2) :
    Comes D (Bands.Spins.evReport l C k) (fun w => 384 * Bands.Spins.evenSum C (profile w) k) := by
  have he (w) : 384 * Bands.Spins.evenSum C (profile w) k =
      Dots.total (List.range 26) fun i => Dots.total (List.range 26) fun j =>
        384 * ((C k i j:ℝ) * profile w (2*k) (i,j)) := by
    simp only [Bands.Spins.total_range,Bands.Spins.evenSum,mul_sum]
  simp only [he]
  unfold Bands.Spins.evReport
  apply collect_ok (f:=fun w i => Dots.total (List.range 26) fun j =>
    384 * ((C k i j:ℝ) * profile w (2*k) (i,j)))
  intro i _
  apply collect_ok (f:=fun w j => 384 * ((C k i j:ℝ) * profile w (2*k) (i,j)))
  exact fun j _ => h.unit (by omega) _ _

end Sheet
end XY.Square.Layers
