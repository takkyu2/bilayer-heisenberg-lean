module

public import Bilayer.Tight.Bound

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Spin
open Function Translation

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j : R} {D M : Finset R} {k l : Key R} {x y : Poly R}

/-! # Magnetic basis in the triplet subspace -/

def h : ℂ := ↑(Real.sqrt (1/2))

def frame : Color → Color → ℂ :=
  ![![1,0,0,0], ![0,h,h,0], ![0,h,-h,0], ![0,0,0,1]]

def opposite : Color → Color := ![0,2,1,3]

theorem hh : h*h = 1/2 := by
  rw [← sq,h,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

@[simp] theorem conj_h : conj h = h := by simp [h]

theorem symmetric (a b : Color) : conj (frame a b) = frame b a := by
  fin_cases a <;> fin_cases b <;> simp [frame]

theorem orthogonal (a b : Color) :
    ∑ c, conj (frame a c) * frame b c = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_succ,frame,hh]

def cap (a b : Color) : Prop := a ≠ 0 ∧ opposite a = b

instance (a b : Color) : Decidable (cap a b) := by unfold cap; infer_instance

theorem signed (a b : Color) :
    ∑ c ∈ colors, (pol c:ℂ) * (frame a c * frame b c) =
      if cap a b then 1 else 0 := by
  rw [show colors = {1,2,3} from by decide]
  fin_cases a <;> fin_cases b <;> norm_num [frame,pol,cap,opposite,hh]

def vec (k : Key R) : Poly R := ⟨fun l => ∏ i, frame (k i) (l i)⟩

omit [DecidableEq R] in
theorem vec_apply (k l : Key R) : vec k l = ∏ i, frame (k i) (l i) := rfl

theorem basis_form (k l : Key R) : form (vec k) (vec l) = if k = l then 1 else 0 := by
  unfold form
  simp only [vec_apply,map_prod,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ => Color) (fun i a => conj (frame (k i) a) * frame (l i) a)]
  simp only [orthogonal,prod_boole,mem_univ,forall_const,← funext_iff]

omit [DecidableEq R] in
theorem basis_lies (k : Key R) : Lies (occ k) (vec k) := by
  intro l hl
  ext i
  have hm : frame (k i) (l i) ≠ 0 := by
    intro h₀
    exact hl (prod_eq_zero (mem_univ i) h₀)
  simp only [mem_occ]
  generalize k i = a, l i = b at *
  fin_cases a <;> fin_cases b <;> simp [frame] at *

end Bilayer.Triplet.Cluster.Spin
