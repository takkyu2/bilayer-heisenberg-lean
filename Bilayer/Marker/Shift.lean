module

public import Bilayer.Marker.Iso
public import Bilayer.Diagram.Matrix

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Marker
open Function


variable {R : Type} [Fintype R] [DecidableEq R]
variable {x y : Poly R} {i j : R} {M : Finset R}

open Diagram
variable {z u : ℝ} {X Y Z F T : Poly R}

/-! # Transport of local operations on the two physical sites -/

@[simp] theorem lift_shift (i j : R) (x : Poly R) :
    lift (shift i j x) = shift (some i) (some j) (lift x) := by
  ext k
  have he : changeKey (Equiv.swap (some i) (some j)) k ∘ some =
      changeKey (Equiv.swap i j) (k ∘ some) := by
    funext r
    by_cases h : r = i
    · simp [h,key_at]
    by_cases h' : r = j <;> simp [h,h',key_at,Equiv.swap_apply_def]
  have ha : changeKey (Equiv.swap (some i) (some j)) k none = k none := by
    simp [key_at,Equiv.swap_apply_def]
  rw [shift,shift,lift_apply,pull_apply,pull_apply,lift_apply,ha,he]

@[simp] theorem lift_cord (z : ℝ) (i j : R) :
    lift (cord z i j) = cord z (some i) (some j) := by
  rw [cord,cord,map_smul,lift_metric]

@[simp] theorem lift_cut (z : ℝ) (i j : R) (x : Poly R) :
    lift (Diagram.trace z i j x) = Diagram.trace z (some i) (some j) (lift x) := by
  rw [Diagram.trace,Diagram.trace,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,lift_trace]

theorem slice_other (hx : Clear i x) (a : Color) (ha : a ≠ 0) :
    slice i a (x*y) = x * slice i a y := by
  have eq : hit i (x*y) = x * hit i y := by rw [hit_mul,hx,zero_mul,zero_add]
  rw [hit_tiles,hit_tiles,mul_sum] at eq
  have hs := congrArg (slice i a) eq
  rw [map_sum,map_sum,sum_eq_single_of_mem a (mem_colors.mpr ha),
    sum_eq_single_of_mem a (mem_colors.mpr ha)] at hs
  · rw [mul_left_comm,slice_tile i a ha (clear_slice _ _ _),
      slice_tile i a ha (hx.mul (clear_slice _ _ _)),ite_eq_left rfl,ite_eq_left rfl] at hs
    exact hs
  · intro b hb he
    rw [mul_left_comm,slice_tile i a (mem_colors.mp hb) (hx.mul (clear_slice _ _ _)),ite_eq_right he]
  intro b hb he
  rw [slice_tile i a (mem_colors.mp hb) (clear_slice _ _ _),ite_eq_right he]

theorem cut_other (hi : Clear i x) (hj : Clear j x) (z : ℝ) (y : Poly R) :
    Diagram.trace z i j (x*y) = x * Diagram.trace z i j y := by
  rw [Diagram.trace,LinearMap.smul_apply,LinearMap.smul_apply,mul_smul_comm,trace_eq,trace_eq,mul_sum]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [slice_other hi _ (mem_colors.mp ha),slice_other hj _ (mem_colors.mp ha),mul_smul_comm]

end Bilayer.Triplet.Cluster.Marker
