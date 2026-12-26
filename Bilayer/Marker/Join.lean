module

public import Bilayer.Marker.Tile

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

/-! # Restoring a column from its contraction with the auxiliary tensor -/

theorem transfer_filled (hy : Filled i y) : Filled none (transfer i y) := by
  have h := pull_hit (Equiv.swap (some i) none) (some i) (lift y)
  rw [lift_filled hy,Equiv.swap_apply_left] at h
  exact h.symm

theorem transfer_clear (i : R) (y : Poly R) : Clear (some i) (transfer i y) := by
  have h := pull_hit (Equiv.swap (some i) none) none (lift y)
  rw [clear_lift,map_zero,Equiv.swap_apply_right] at h
  exact h.symm

theorem marked_filled (i : R) (V : Op R) : Filled none (marked i V) := by
  unfold Filled marked
  rw [map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [map_smul, ((lies_tile none (mem_colors.mp ha)).filled (mem_singleton_self _)).mul _]

@[simp] theorem total_transfer (i : R) (y : Poly R) :
    total (transfer i y) = total y := by rw [transfer,total_pull,total_lift]

theorem recover {V : Op R} (h : i ≠ j) (hv : OnPair i j V)
    (hi : Filled i y) (hj : Clear j y) :
    tracePair (some none) none
      (lift (marked i V) * transfer none (transfer i y)) = lift (lift (V y)) := by
  rw [trace_prod (by simp) (clear_lift _) (transfer_clear _ _)]
  conv_rhs => rw [← show hit i y = y from hi,hit_tiles,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← lift_slice,marked_eq V ha,slice_transfer (transfer_filled hi) ha,
    slice_transfer hi ha,map_smul,smul_mul_assoc,smul_smul,sq_pol,one_smul,
    mul_comm (tile i a),hv _ _ (clear_slice _ _ _) (slice_clear_other h hj _),
    lift_mul,lift_mul,mul_comm]

theorem contraction (h : i ≠ j) (hi : Filled i x) (hj : Clear j x)
    (hx : Isotropic x) (hi' : Clear i y) (hj' : Filled j y) :
    total (tracePair i j (x*y)) ≤ (Real.sqrt 3/3)*total x*total y := by
  apply total_pair_columns
  intro M N
  have hm := lies_slab M x
  have hn := lies_slab N y
  by_cases hd : Disjoint M N
  · rw [(lies_trace (hm.mul hn) i j).total,hm.total,hn.total]
    exact (amp_trace_prod h hm hn hd (filled_slab hi _) (clear_slab hj _)
      (clear_slab hi' _) (filled_slab hj' _) (hx.restrict _).2 (hx.restrict _).1).le
  rw [hm.mul_zero hn hd,map_zero,total_zero]
  exact mul_nonneg (mul_nonneg (by positivity) (total_nonneg _)) (total_nonneg _)

theorem marked_bound {V : Op R} (h : i ≠ j) (hv : OnPair i j V)
    (hi : Filled i y) (hj : Clear j y) (hK : Isotropic (lift (marked i V))) :
    total (V y) ≤ (Real.sqrt 3/3)*total (marked i V)*total y := by
  have he := contraction (i:=some none) (j:=none) (by simp)
    (lift_filled (marked_filled _ _)) (clear_lift _) hK
    (transfer_clear _ _) (transfer_filled (transfer_filled hi))
  rwa [recover h hv hi hj,total_lift,total_lift,total_lift,total_transfer,total_transfer] at he

end Bilayer.Triplet.Cluster.Marker
