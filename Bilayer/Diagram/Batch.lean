module

public import Bilayer.Diagram.Splice

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Integer linear combinations of matchings -/

abbrev Entry := ℤ × Net
abbrev Batch := List Entry

def read (n : ℕ) (z : ℝ) (T : Batch) : BellVec n :=
  (T.map fun e => (e.1:ℂ) • localNet n z e.2).sum

def occupied (p : Cell) (T : Batch) := T.all fun e => decide (p ∈ ends e.2)
def avoids (p : Cell) (T : Batch) := T.all fun e => decide (p ∉ ends e.2)
def usable (c : Chart) (T : Batch) := T.all fun e => ok c e.2

def times (k : ℤ) (T : Batch) : Batch := T.map fun e => (k*e.1,e.2)
def crossed (T : Batch) : Batch := T.map fun e => (e.1,relabel (Equiv.swap 0 east) e.2)
def contraction (T : Batch) : Batch :=
  T.map fun e => let q := splice e.2; (e.1*q.1,q.2)

def binary (T U : Batch) : Batch :=
  T.flatMap fun e => U.map fun f => (e.1*f.1, e.2++f.2)
def clean (T : Batch) : Batch := T.filter fun e => decide (e.1 ≠ 0 ∧ (ends e.2).Nodup)

variable {n : ℕ} {z : ℝ} {c : Chart} {T U : Batch}

@[simp] theorem read_nil (n : ℕ) (z : ℝ) : read n z [] = 0 := rfl

theorem read_cons (n : ℕ) (z : ℝ) (e : Entry) (T : Batch) :
    read n z (e::T) = (e.1:ℂ) • localNet n z e.2 + read n z T := rfl

theorem read_append (n : ℕ) (z : ℝ) (T U : Batch) :
    read n z (T++U) = read n z T + read n z U := by simp [read]

theorem read_times (n : ℕ) (z : ℝ) (k : ℤ) (T : Batch) :
    read n z (times k T) = (k:ℂ) • read n z T := by
  induction T with
  | nil => simp [times]
  | cons e T ih =>
    rw [times,List.map_cons,read_cons,read_cons,smul_add,smul_smul,← ih,Int.cast_mul]; rfl

theorem read_binary (n : ℕ) (z : ℝ) (T U : Batch) :
    read n z (binary T U) = read n z T * read n z U := by
  induction T with
  | nil => simp [binary]
  | cons e T ih =>
    rw [binary,List.flatMap_cons,read_append,← binary,ih,read_cons,add_mul]
    congr 1
    clear ih
    induction U with
    | nil => simp
    | cons f U i =>
      rw [List.map_cons,read_cons,read_cons,mul_add,i]
      simp only [localNet,weave_append,Int.cast_mul,smul_mul_assoc,mul_smul_comm,smul_smul]
      rw [mul_comm (e.1:ℂ)]

theorem read_clean (n : ℕ) (z : ℝ) (T : Batch) :
    read n z (clean T) = read n z T := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [clean,List.filter_cons,← clean,read_cons]
    split
    · rw [read_cons,ih]
    next h =>
      rw [ih]
      by_cases hd : (ends e.2).Nodup
      · simp [hd] at h; simp [h]
      simp [localNet,weave_zero z (wrap n) hd]

theorem read_crossed (hc : c.Fits n) (hz : 0 < z) (h : usable c T) :
    read n z (crossed T) = shift 0 (ex n) (read n z T) := by
  induction T with
  | nil => simp [crossed]
  | cons e T ih =>
    simp only [usable,List.all_cons,Bool.and_eq_true] at h
    rw [crossed,List.map_cons,← crossed,read_cons,read_cons,map_add,map_smul,ih h.2,
      shift_local hc hz h.1]

theorem read_contraction (hc : c.Fits n) (hz : 0 < z) (h : usable c T)
    (h₀ : occupied 0 T) (h₁ : occupied east T) :
    read n z (contraction T) = trace z 0 (ex n) (read n z T) := by
  induction T with
  | nil => simp [contraction]
  | cons e T ih =>
    simp only [usable,occupied,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h h₀ h₁
    rw [contraction,List.map_cons,← contraction,read_cons,read_cons,map_add,map_smul,
      ih h.2 h₀.2 h₁.2,splice_exact hc hz h.1 h₀.1 h₁.1,smul_smul]
    simp only [Int.cast_mul,Int.cast_natCast]

theorem read_iso (hz : 0 < z) (n : ℕ) (T : Batch) : Isotropic (read n z T) := by
  constructor
  · simp only [read,localNet,map_list_sum,List.map_map,comp_def,map_smul,(weave_iso hz _ _).1]
  intro a
  simp only [read,localNet,map_list_sum,List.map_map,comp_def,map_smul,(weave_iso hz _ _).2 a]

theorem copies_iso (hz : 0 < z) (n : ℕ) (T : Batch) : Isotropic (copies n (read n z T)) := by
  induction T with
  | nil => simp [Isotropic,EvenColors]
  | cons e T ih =>
    have h := summed_iso hz n e.2
    rw [read_cons,map_add,map_smul]
    unfold summed at h
    exact ⟨by rw [map_add,map_smul,h.1,ih.1],fun a => by rw [map_add,map_smul,h.2 a,ih.2 a]⟩

end Bilayer.Triplet.Cluster.Diagram
