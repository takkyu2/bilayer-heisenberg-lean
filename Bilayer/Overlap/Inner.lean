module

public import Bilayer.Counted.Criterion

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j k l : R} {x y : Poly R} {z : ℝ}

/-! # The three matchings of four sites have mutual inner product 3 -/

def apart (i j k l : R) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

def two (i j k l : R) := metric i j * metric k l

theorem flip_last (i j k l : R) : two i j k l = two i j l k := by
  rw [two,two,metric_swap k l]

theorem metric_self (h : i ≠ j) : form (metric i j) (metric i j) = 3 := by
  have h₁ : form (1 : Poly R) 1 = 1 := (form_ket 0 0).trans (ite_eq_left rfl)
  have ht := form_trace i j 1 (metric i j * 1)
  rw [trace_metric h (clear_one _) (clear_one _),form_smul_right,h₁,mul_one,mul_one] at ht
  exact ht

theorem two_self (h : apart i j k l) : form (two i j k l) (two i j k l) = 9 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  rw [two,form_trace,trace_metric a ((lies_metric _ _).clear (by simp [b,c]))
    ((lies_metric _ _).clear (by simp [d,e])),form_smul_right,metric_self f]
  norm_num

theorem cross (h : apart i j k l) : form (two i j k l) (two i k j l) = 3 := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  have ht := metric_join a b d c e (clear_one _) (clear_one _)
  rw [mul_one,mul_one] at ht
  rw [two,two,form_trace,ht,metric_self f]

theorem form_plus (x y w : Poly R) : form (x + y) w = form x w + form y w := by
  simp only [form,Triplet.add_apply,map_add,add_mul,sum_add_distrib]

theorem plus_form (x y w : Poly R) : form w (x + y) = form w x + form w y := by
  simp only [form,Triplet.add_apply,mul_add,sum_add_distrib]

end Bilayer.Triplet.Cluster.Diagram.Overlap
