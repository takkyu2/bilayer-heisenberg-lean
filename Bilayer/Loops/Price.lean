module

public import Bilayer.Loops.Scale

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

variable {s : Units} {t : ℝ} {d : ℕ} {T : Rows} {A : Pairs}

def payment (s : Units) (d : ℕ) (A : Pairs) (T : Rows) : ℕ :=
  ceiling A.length T * s.P^A.length * s.N^d * unit / (s.D^d * s.Q^A.length) + 1

theorem payment_le (h : Domain s z t) (ht : common A T) (d : ℕ) :
    t^d * total (value n z T) ≤ cash (payment s d A T) := by
  have h₀ := h.nonneg
  have h₁ := h.denom
  have h₂ := grouped_norm n h.pos ht
  rw [h.val] at h₂
  have hu := unit_pos
  have hp := h.qpos
  have hr := safe_div (ceiling A.length T * s.P^A.length * s.N^d * unit)
    (s.D^d * s.Q^A.length) (by push_cast; positivity)
  push_cast only [Nat.cast_mul,Nat.cast_pow] at hr
  calc
    _ ≤ s.limit^d * ((ceiling A.length T:ℝ) * s.share^A.length) := by
      gcongr
      · exact total_nonneg _
      · exact pow_nonneg (h₀.trans h.le) _
      · exact h.le
    _ = ((ceiling A.length T:ℝ)*s.P^A.length*s.N^d*unit/((s.D:ℝ)^d*s.Q^A.length)) / unit := by
      unfold Units.limit Units.share
      rw [div_pow,div_pow]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hr hu.le

end Bilayer.Triplet.Cluster.Diagram.Loops
