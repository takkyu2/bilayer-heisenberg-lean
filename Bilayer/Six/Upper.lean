module

public import Bilayer.Six.Sparse

@[expose] public section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate BigOperators

namespace Bilayer.Dynamic.Six
open Translation Response Bilayer.Order
open Ward hiding wave kernel
open Fourth

variable {P : Period} {n : ℕ} {g : ℝ} {u : Wave (box n g)}
variable {a b c d e f : Addr}
set_option maxHeartbeats 600000

/-! The order of the two insertions can be exchanged after summing
against a ground vector. This permits a triangular rather than a square
evaluation of the coincident fifth moment. -/

variable {A B : List Arm}

theorem sparse_append_left (A B C : List Arm) :
    sparseEnergy (A ++ B) C = sparseEnergy A C ++ sparseEnergy B C := by
  simp only [sparseEnergy,List.flatMap_append]

theorem sparse_append_right (u : Wave (box n g)) (A B C : List Arm) :
    val u (sparseEnergy A (B ++ C)) = val u (sparseEnergy A B) + val u (sparseEnergy A C) := by
  induction A with
  | nil => simp [sparseEnergy]
  | cons a A ih =>
    simp only [sparseEnergy,List.flatMap_cons,List.flatMap_append,val_append] at ih ⊢
    rw [ih]
    ring

def upperPart : List Arm → Lin
  | [] => []
  | a::A => sparseEnergy [a] [a] ++ Lin.mul 2 (sparseEnergy [a] A) ++ upperPart A

variable (hn : 12 < side n) (hg : 0 ≤ g) (hu : Ground (box n g) u)
include hn hg hu

theorem sparse_symm (ha : core A) (hb : core B) :
    val u (sparseEnergy A B) = val u (sparseEnergy B A) := by
  rw [sparse_val hn hg hu ha hb,sparse_val hn hg hu hb ha,stationary hn hg hu ha hb]

theorem upper_val (ha : core A) : val u (upperPart A) = val u (sparseEnergy A A) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [core,List.all_cons,Bool.and_eq_true] at ha
    have h : core [a] := by simp [core,ha.1]
    have hc (B : List Arm) :
        sparseEnergy (a::A) B = sparseEnergy [a] B ++ sparseEnergy A B :=
      sparse_append_left [a] A B
    rw [upperPart,val_append,val_append,val_mul,ih ha.2,hc,val_append,
      show a :: A = [a] ++ A from rfl,
      sparse_append_right,sparse_append_right,sparse_symm hn hg hu ha.2 h]
    norm_num
    ring

theorem upper_nonneg (ha : core A) : 0 ≤ val u (upperPart A) := by
  rw [upper_val hn hg hu ha,sparse_val hn hg hu ha ha]
  exact mul_nonneg (by norm_num) (energy_pos hn hg hu ha)

theorem origin_five : val u (upperPart (treeAt home)) = 6912 * around u 5 home := by
  have hc : core (treeAt home) := core_tree (a:=home) (by norm_num [Close,Pauli.Patch.Inside,home])
  have h := sparse5_val hn hg hu (a:=home) (by norm_num [Close,Pauli.Patch.Inside,home])
  rw [upper_val hn hg hu hc]
  exact h

end Bilayer.Dynamic.Six
