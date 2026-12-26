module

public import Bilayer.Interior.Side.Project

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Interior.Side
open Marker Marker.Exchange Function Translation Spin Corner Paths


variable {n : ℕ} {i j k f : Rung n} {M S : Finset (Rung n)}
variable {C Y : BellVec n}
variable {z u v A B r b t : ℝ}

variable {R : ℝ} {f : ℕ → ℝ}

def debit (z u v A B R r b : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  estimate (q z) u v (A+(r-b)) (B+b) (reward z u A B R r b f) d

def budget (z u v A B r b : ℝ) (f : ℕ → ℝ) (d : ℕ) :=
  debit z u v A B r 0 0 f d + 4*debit z u v A B r (1/2*r) (1/2*b) f d +
    debit z u v A B r r b f d

theorem at_point (f : ℕ → ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hw : 0 ≤ b) (hr : b ≤ r) {d : ℕ} (hd : d ≤ 4) :
    net z u v (A+(r-b)) (B+b) (reward z u A B R r b f) d ≤
      debit z u v A B R r b f d + 4*credit (raised u) :=
  upper _ hz hu hv (add_nonneg ha (sub_nonneg.mpr hr)) (add_nonneg hb hw) hd

theorem average_le (f : ℕ → ℝ) (hz : 0 < z) (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 ≤ A)
    (hb : 0 ≤ B) (hw : 0 ≤ b) (hr : b ≤ r) {d : ℕ} (hd : d ≤ 4) :
    full z u v A B r b f d ≤ budget z u v A B r b f d + 6*4*credit (raised u) := by
  have hc := at_point (R:=r) f hz hu hv ha hb (b:=0) le_rfl le_rfl hd
  have hh := at_point (R:=r) (r:=1/2*r) f hz hu hv ha hb (b:=1/2*b)
    (by positivity) (by linarith) hd
  have hf := at_point (R:=r) f hz hu hv ha hb hw hr hd
  rw [sub_zero,add_zero,add_zero] at hc
  rw [← mul_sub] at hh
  unfold full budget
  linarith only [hc,hh,hf]

end Bilayer.Triplet.Cluster.Interior.Side
