module

public import Bilayer.Diagram.Polynomial

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Coefficient extraction and absolute control of the unexpanded tail -/

def terms (j : ℕ) (A : Series) : Batch :=
  A.flatMap fun a => if a.degree = j then a.entries else []

def above (m : ℕ) (A : Series) := A.filter fun a => decide (m < a.degree)

def discard (T : Batch) := T.filter fun e => !e.2.isEmpty

def colour (T : Batch) : Batch :=
  T.map fun e => (2*(e.2.length:ℤ)*e.1,e.2)

variable {n D : ℕ} {z t : ℝ} {c : Chart} {A : Series}

theorem split_degree (n : ℕ) (z t : ℝ) (A : Series) (m : ℕ) :
    calcSum n z t A =
      (∑ j ∈ range (m+1), (t:ℂ)^j • read n z (terms j A)) + calcSum n z t (above m A) := by
  induction A with
  | nil => simp [above,terms]
  | cons a A ih =>
    have hx (j : ℕ) : (t:ℂ)^j • read n z (terms j (a::A)) =
        (if a.degree = j then a.val n z t else 0) + (t:ℂ)^j • read n z (terms j A) := by
      rw [terms,List.flatMap_cons,← terms,read_append,smul_add]
      split
      next e => rw [← e]; rfl
      rw [read_nil,smul_zero]
    rw [calc_cons,ih,sum_congr rfl (fun j _ => hx j),sum_add_distrib,sum_ite_eq,
      above,above,List.filter_cons]
    simp only [mem_range,Nat.lt_succ_iff]
    by_cases h : m < a.degree
    · rw [ite_eq_right (not_le.mpr h),ite_eq_left (decide_eq_true h),calc_cons]; abel
    rw [ite_eq_left (le_of_not_gt h),ite_eq_right (by simpa using h)]; abel

theorem Valid.above' (h : Valid n z t A) (m : ℕ) : Valid n z t (above m A) :=
  fun a ha => h a (List.mem_filter.mp ha).1

theorem strip_discard (n : ℕ) (z : ℝ) (T : Batch) :
    stripVac (copies n (read n z (discard T))) = stripVac (copies n (read n z T)) := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [discard,List.filter_cons,← discard,read_cons,map_add,map_add]
    split
    · rw [read_cons,map_add,map_add,ih]
    next h =>
      have he : e.2 = [] := by simpa using h
      rw [ih,he,localNet,weave_nil,map_smul,map_smul,copies_eq (1 : BellVec n)]
      simp only [pull_one,map_sum,stripVac_one,sum_const_zero,smul_zero,zero_add]

theorem strip_collect (hc : c.Fits n) (hz : 0 < z) (T : Batch) :
    stripVac (copies n (read n z (collect c (discard T)))) =
      stripVac (copies n (read n z T)) := by
  rw [copies_collect hc hz,strip_discard]

theorem read_colour (n : ℕ) (z : ℝ) (T : Batch) :
    read n z (colour T) = number (read n z T) := by
  induction T with
  | nil => simp [colour]
  | cons e T ih =>
    rw [colour,List.map_cons,← colour,read_cons,read_cons,map_add,map_smul,ih]
    simp only [localNet,number_weave,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,smul_smul]
    rw [mul_comm (2 * (e.2.length:ℂ))]

theorem inverse_degree (n : ℕ) (z : ℝ) (ht : 0 < t) (A : Series) (m : ℕ)
    (ha : ∀ a ∈ A, 0 < a.degree ∧ a.degree ≤ m + 1) :
    (t:ℂ)⁻¹ • number (calcSum n z t A) =
      ∑ j ∈ range (m+1), (t:ℂ)^j • read n z (colour (terms (j+1) A)) := by
  have he : above (m+1) A = [] := List.filter_eq_nil_iff.mpr fun a h =>
    by simp [not_lt.mpr (ha a h).2]
  have h₀ : terms 0 A = [] := by
    clear he
    induction A with
    | nil => rfl
    | cons a A ih =>
      simp only [List.forall_mem_cons] at ha
      rw [terms,List.flatMap_cons,← terms,ih ha.2,ite_eq_right ha.1.1.ne',List.append_nil]
  rw [split_degree n z t A (m+1),he,calc_nil,add_zero,sum_range_succ',h₀,read_nil,
    smul_zero,add_zero,map_sum,smul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hn : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [map_smul,read_colour,pow_succ',smul_smul,inv_mul_cancel_left₀ hn]

end Bilayer.Triplet.Cluster.Diagram
