module

public import Bilayer.Angular.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Reach
open Translation Response Bilayer.Order Bilayer.Dynamic

open Ward hiding wave kernel amplitude
open scoped BigOperators
open Cert Signal
variable {n m : ℕ} {g : ℝ} {u : Wave (box n g)}

/-! # Finite spatial support of the third moment -/

variable {x y : Addr}

theorem orient_close {r : ℕ} (h : Close r x) (f : Frame) : Close r (orient f x) := by
  rcases f with ⟨_|_,_|_,_|_⟩ <;>
    simp [Close,Pauli.Patch.Inside,orient,turnCell,and_comm] at h ⊢ <;> exact h

theorem inj (hn : 26 < side n) (p : Pose n) (hx : Close 13 x) (hy : Close 13 y) :
    view p x = view p y ↔ x = y := by
  refine ⟨fun h => ?_,congrArg _⟩
  simp only [view,place,Prod.mk.injEq,add_right_inj,Bool.xor_right_inj] at h
  have he : orient p.1 x = orient p.1 y := Prod.ext
    (Pauli.Patch.q_inj (box_large 0 hn) (orient_close hx _) (orient_close hy _) h.1) h.2
  simpa only [undo_orient] using congrArg (orient (undo p.1)) he

theorem fan_far (g : ℝ) (hx : Close 12 x) (hf : ¬Close 3 x) (A : Addr → ℝ)
    (h : ∀ j, Close 13 j → ¬ Close 2 j → A j = 0) :
    fan g x A = 0 := by
  have a : A (join x vertical) = 0 := by
    apply h <;> simp [Close,Pauli.Patch.Inside,Dynamic.join,vertical,abs_le] at * <;> omega
  have e0 : A (join x east) = 0 := by
    apply h <;> simp [Close,Pauli.Patch.Inside,Dynamic.join,east,abs_le] at * <;> omega
  have e1 : A (join x north) = 0 := by
    apply h <;> simp [Close,Pauli.Patch.Inside,Dynamic.join,north,abs_le] at * <;> omega
  have e2 : A (join x west) = 0 := by
    apply h <;> simp [Close,Pauli.Patch.Inside,Dynamic.join,west,abs_le] at * <;> omega
  have e3 : A (join x south) = 0 := by
    apply h <;> simp [Close,Pauli.Patch.Inside,Dynamic.join,south,abs_le] at * <;> omega
  simp [fan,a,e0,e1,e2,e3]

theorem fan_zero {d : ℕ} (hx : Close d x) {A : Addr → ℝ}
    (h : ∀ j, Close (d+1) j → A j = 0) :
    fan g x A = 0 := by
  rw [fan_congr hx (V:=fun _ => 0) h]
  simp [fan]

theorem separated (hn : 26 < side n) (p : Pose n) (hx : Close 13 x) (hf : ¬ Close 2 x)
    (hy : Close 2 y) : view p x ≠ view p y := by
  rw [Ne,inj hn p hx (show Close 13 y by simp only [Close,Pauli.Patch.Inside] at *; omega)]
  rintro rfl
  exact hf hy

end Bilayer.Reach
