module

public import Bilayer.Range.Path

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Range
open Translation Response Bilayer.Order Sweep


def Receipt (z : ℕ → ℕ) (b : Bool) (s : List Path) (u : ℤ) : Prop :=
  u * priceInt z b ≤ 10000000000000000 * total z (plate b) s

instance (z : ℕ → ℕ) (b : Bool) (s : List Path) (u : ℤ) : Decidable (Receipt z b s u) := by
  unfold Receipt; infer_instance

variable {z : ℕ → ℕ} {b : Bool} {s t : List Path} {u v : ℤ}

theorem Receipt.add (hs : Receipt z b s u) (ht : Receipt z b t v) :
    Receipt z b (s ++ t) (u+v) := by
  unfold Receipt total at *
  rw [List.map_append,List.sum_append,mul_add,add_mul]
  exact add_le_add hs ht

theorem Receipt.finish {j m : ℕ} (h : Receipt z b s u)
    (hs : s = paths b) (hu : 100000000 * 2 * (j:ℤ) * m ≤ u) : Beats z j m b := by
  unfold Receipt at h
  rw [hs,sum_paths] at h
  have hh := mul_le_mul_of_nonneg_right hu (priceInt_pos z b).le
  unfold Beats
  linarith only [hh,h]

end Bilayer.Range
