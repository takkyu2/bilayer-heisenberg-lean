module

public import Bilayer.Diagram.Matrix

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram
open Function Translation

/-! # Products of pair tensors on labelled points

A repeated vertex gives zero. All formulas, including the differentiation
with respect to a marked site, allow such words as input. -/

abbrev Leg := Cell × Cell
abbrev Net := List Leg

def ends (w : Net) := w.flatMap fun p => [p.1,p.2]
def relabel (f : Cell → Cell) (w : Net) : Net := w.map (Prod.map f f)

variable {R : Type} [Fintype R] [DecidableEq R] {z : ℝ}

def weave (z : ℝ) (f : Cell → R) (w : Net) : Poly R :=
  (w.map fun p => cord z (f p.1) (f p.2)).prod

variable {i j : R} {w : Net} {f : Cell → R}

@[simp] theorem weave_nil (z : ℝ) (f : Cell → R) : weave z f [] = 1 := rfl
theorem weave_cons (z : ℝ) (f : Cell → R) (p : Leg) (w : Net) :
    weave z f (p::w) = cord z (f p.1) (f p.2) * weave z f w := rfl

theorem weave_append (z : ℝ) (f : Cell → R) (w v : Net) :
    weave z f (w++v) = weave z f w * weave z f v := by simp [weave]

theorem weave_relabel (z : ℝ) (f : Cell → R) (w : Net) (e : Cell → Cell) :
    weave z f (relabel e w) = weave z (f ∘ e) w := by simp [weave,relabel,Function.comp_def]

theorem pull_weave (hz : 0 < z) (f : Cell → R) (w : Net) (e : Equiv.Perm R) :
    pull e (weave z f w) = weave z (e ∘ f) w := by
  induction w with
  | nil => simp
  | cons p w ih => rw [weave_cons,pull_mul,pull_cord hz,ih]; rfl

theorem weave_eq {g : Cell → R} (z : ℝ) (h : ∀ a ∈ ends w, f a = g a) :
    weave z f w = weave z g w := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    simp only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.forall_mem_cons] at h
    rw [weave_cons,weave_cons,h.1,h.2.1,ih h.2.2]

theorem weave_filled (z : ℝ) (f : Cell → R) {a : Cell} (ha : a ∈ ends w) :
    Filled (f a) (weave z f w) := by
  induction w with
  | nil => simp [ends] at ha
  | cons p w ih =>
    rw [show ends (p::w) = p.1::p.2::ends w from rfl,List.mem_cons,List.mem_cons] at ha
    rw [weave_cons]
    rcases ha with rfl|rfl|ha
    · exact (cord_left ..).mul _
    · exact (cord_right ..).mul _
    exact (ih ha).mul_right _

theorem weave_clear (z : ℝ) (h : ∀ a ∈ ends w, i ≠ f a) :
    Clear i (weave z f w) := by
  induction w with
  | nil => exact clear_one _
  | cons p w ih =>
    simp only [ends,List.flatMap_cons,List.cons_append,List.nil_append,List.forall_mem_cons] at h
    exact (cord_clear h.1 h.2.1 z).mul (ih h.2.2)

theorem weave_zero (z : ℝ) (f : Cell → R) (h : ¬(ends w).Nodup) :
    weave z f w = 0 := by
  induction w with
  | nil => simp [ends] at h
  | cons p w ih =>
    rw [weave_cons]
    rw [show ends (p::w) = p.1::p.2::ends w from rfl,List.nodup_cons,List.mem_cons,
      List.nodup_cons] at h
    by_cases h₁ : p.1 = p.2
    · rw [h₁,cord_self,zero_mul]
    by_cases h₂ : p.1 ∈ ends w
    · exact (cord_left ..).mul_zero (weave_filled z f h₂)
    by_cases h₃ : p.2 ∈ ends w
    · exact (cord_right ..).mul_zero (weave_filled z f h₃)
    rw [ih (by tauto),mul_zero]

theorem weave_iso (hz : 0 < z) (f : Cell → R) (w : Net) : Isotropic (weave z f w) := by
  induction w with
  | nil => simp [Isotropic,EvenColors]
  | cons p w ih =>
    have h := iso_cord hz (f p.1) (f p.2)
    exact ⟨by rw [weave_cons,paint_mul,h.1,ih.1],fun c => by
      rw [weave_cons,reflect_mul,h.2 c,ih.2 c]⟩

theorem total_weave (hz : 0 < z) (f : Cell → R) (w : Net) :
    total (weave z f w) ≤ (3*q z)^w.length := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have h := q_pos hz
    rw [weave_cons,List.length_cons,pow_succ']
    exact (total_mul _ _).trans (mul_le_mul (total_cord hz _ _) ih (total_nonneg _) (by positivity))

theorem number_cord (z : ℝ) (i j : R) : number (cord z i j) = (2:ℂ) • cord z i j := by
  by_cases h : i = j
  · simp [h]
  let M : Finset R := {i,j}
  have h₁ := slab_number M (cord z i j)
  rw [(lies_cord i j z).slab_eq,ite_eq_left rfl] at h₁
  have h₂ : number (cord z i j) = slab M (number (cord z i j)) := by
    rw [Lies.slab_eq (M:=M),ite_eq_left rfl]
    intro k hk
    apply lies_cord i j z k
    intro he
    simp [he] at hk
  rw [h₂,h₁]
  simp [M,h]

theorem number_weave (z : ℝ) (f : Cell → R) (w : Net) :
    number (weave z f w) = (2*w.length:ℂ) • weave z f w := by
  induction w with
  | nil => rw [weave_nil,number_eq]; simp [hit_one]
  | cons p w ih =>
    rw [weave_cons,number_mul,number_cord,ih,smul_mul_assoc,mul_smul_comm,List.length_cons]
    push_cast
    module

end Bilayer.Triplet.Cluster.Diagram
