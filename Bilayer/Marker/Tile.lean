module

public import Bilayer.Marker.Norm
public import Bilayer.Cluster.Hopping

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

/-! # The auxiliary colour and the open column -/

@[simp] theorem lift_tile (i : R) (a : Color) :
    lift (tile i a) = tile (some i) a := by
  rw [tile,lift_ket,tile]
  congr 1
  funext v
  cases v <;> simp [pad,point]

@[simp] theorem lift_metric (i j : R) :
    lift (metric i j) = metric (some i) (some j) := by
  simp only [metric,map_sum,map_smul,lift_mul,lift_tile]

@[simp] theorem lift_slice (i : R) (a : Color) (x : Poly R) :
    lift (slice i a x) = slice (some i) a (lift x) := by
  ext k
  have he : (update k (some i) a) ∘ some = update (k ∘ some) i a := by
    funext b
    by_cases h : b = i <;> simp [h]
  by_cases h : k none = 0 <;> simp [lift_apply,slice_apply,h,he]

@[simp] theorem lift_trace (i j : R) (x : Poly R) :
    lift (tracePair i j x) = tracePair (some i) (some j) (lift x) := by
  simp only [trace_eq,map_sum,map_smul,lift_slice]

def marked (i : R) (V : Op R) : Poly (Option R) :=
  ∑ a ∈ colors, (pol a:ℂ) • (tile none a * lift (V (tile i a)))

def transfer (i : R) (y : Poly R) :=
  pull (Equiv.swap (some i) none) (lift y)

theorem transfer_eq (hy : Filled i y) :
    transfer i y = ∑ a ∈ colors, tile none a * lift (slice i a y) := by
  unfold transfer
  conv_lhs => rw [← show hit i y = y from hy,hit_tiles]
  rw [map_sum,map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [lift_mul,lift_tile,pull_mul,trade_tile (by simp),pull_clear (by simp)
    (lift_clear (clear_slice i a y)) (clear_lift _)]

theorem marked_eq (V : Op R) {a : Color} (ha : a ∈ colors) :
    slice none a (marked i V) = (pol a:ℂ) • lift (V (tile i a)) := by
  rw [marked,map_sum,sum_eq_single_of_mem a ha]
  · rw [map_smul,slice_tile _ _ (mem_colors.mp ha) (clear_lift _),ite_eq_left rfl]
  intro b hb ne
  rw [map_smul,slice_tile _ _ (mem_colors.mp hb) (clear_lift _),ite_eq_right ne,smul_zero]

theorem slice_transfer (hy : Filled i y) {a : Color} (ha : a ∈ colors) :
    slice none a (transfer i y) = lift (slice i a y) := by
  rw [transfer_eq hy,map_sum,sum_eq_single_of_mem a ha]
  · rw [slice_tile _ _ (mem_colors.mp ha) (clear_lift _),ite_eq_left rfl]
  intro b hb ne
  rw [slice_tile _ _ (mem_colors.mp hb) (clear_lift _),ite_eq_right ne]

end Bilayer.Triplet.Cluster.Marker
