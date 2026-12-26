module

public import Bilayer.Loops.Cycle

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Loops
open Function Translation Diagram.Compact Weighted Slices Overlap Stamp

variable {R : Type} [Fintype R] [DecidableEq R] {n : ℕ}
variable {i j k l : R} {x y : Poly R} {z : ℝ}

def common (A : Pairs) (T : Rows) : Prop :=
  ∀ e ∈ T, (ends A).Perm (ends e.2)

def seriesAt (f : ℕ → R) : Rows → Poly R
  | [] => 0
  | (c,U)::T => (c:ℂ) • chord f U + seriesAt f T

def withOne (A : Pairs) : Rows → ℤ
  | [] => 0
  | (c,U)::T => c * (loops A U:ℤ) + withOne A T

def gram : Rows → ℤ
  | [] => 0
  | (c,U)::T => c^2 * 3^U.length + 2*c*withOne U T + gram T

variable {A : Pairs} {T : Rows} {f : ℕ → R}

theorem common.cons {c : ℤ} {V : Pairs} (h : common A ((c,V)::T)) :
    (ends A).Perm (ends V) ∧ common A T :=
  ⟨h _ List.mem_cons_self,fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem self_loops (A : Pairs) : loops A A = 3^A.length := by
  induction A with
  | nil => rfl
  | cons p T ih =>
    cases p
    simp [loops,pick,ih,pow_succ']

theorem withOne_ok (h : common A T) (ha : clearOf f A) :
    form (chord f A) (seriesAt f T) = (withOne A T : ℂ) := by
  induction T with
  | nil => simp [seriesAt,withOne,form]
  | cons e T ih =>
    obtain ⟨c,U⟩ := e
    rw [seriesAt,plus_form,form_smul_right,trace_formula _ h.cons.1 ha,ih h.cons.2,withOne]
    push_cast
    rfl

theorem gram_ok (h : common A T) (ha : clearOf f A) :
    form (seriesAt f T) (seriesAt f T) = (gram T : ℂ) := by
  induction T with
  | nil => simp [seriesAt,gram,form]
  | cons e T ih =>
    obtain ⟨c,U⟩ := e
    obtain ⟨he,ht⟩ := h.cons
    have hu : common U T := fun x hx => he.symm.trans (ht _ hx)
    have hn := (he.map f).nodup_iff.mp ha
    have hc := withOne_ok hu (show clearOf f U from hn)
    have hr : form (seriesAt f T) (chord f U) = (withOne U T : ℂ) := by
      rw [form_comm,hc,map_intCast]
    simp only [seriesAt,form_plus,plus_form,form_smul_left,form_smul_right,map_intCast,
      trace_formula f (List.Perm.refl _) (show clearOf f U from hn),self_loops,hc,hr,ih ht,gram]
    push_cast
    ring

end Bilayer.Triplet.Cluster.Diagram.Loops
