module

public import Bilayer.Overlap.Inner

@[expose] public section
noncomputable section
open Classical Finset Filter Topology
open scoped Matrix ComplexConjugate

namespace Bilayer.Triplet.Cluster.Diagram.Overlap
open Function Translation Compact Weighted

variable {R : Type} [Fintype R] [DecidableEq R]
variable {i j k l : R} {x y : Poly R} {z : ℝ}

/-! # Exact Gram formula on four distinct sites -/

def joined (i j k l : R) (a b c : ℤ) :=
  (a : ℂ) • two i j k l + (b : ℂ) • two i k j l + (c : ℂ) • two i l j k

def quad (a b c : ℤ) := (a+b+c)^2 + 2*(a^2+b^2+c^2)

omit [Fintype R] [DecidableEq R] in
theorem apart.rotate (h : apart i j k l) : apart i k j l :=
  ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩

omit [Fintype R] [DecidableEq R] in
theorem apart.exchange (h : apart i j k l) : apart i j l k :=
  ⟨h.1,h.2.2.1,h.2.1,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.symm⟩

theorem back {x y : Poly R} (h : form x y = 3) : form y x = 3 := by
  rw [form_comm,h,map_ofNat]

theorem joined_form (h : apart i j k l) (a b c : ℤ) :
    form (joined i j k l a b c) (joined i j k l a b c) = 3 * (quad a b c : ℂ) := by
  have h₁ := cross h
  have h₂ := cross h.exchange
  rw [flip_last i j l k] at h₂
  have h₃ := cross h.rotate.exchange
  rw [flip_last i k l j,flip_last i l k j] at h₃
  simp only [joined,form_plus,plus_form,form_smul_left,form_smul_right,map_intCast,
    two_self h,two_self h.rotate,two_self h.exchange.rotate,h₁,h₂,h₃,back h₁,back h₂,back h₃]
  unfold quad
  push_cast
  ring

theorem joined_lies (i j k l : R) (a b c : ℤ) :
    Lies ({i,j} ∪ {k,l}) (joined i j k l a b c) := by
  have h₁ : ({i,j} ∪ {k,l} : Finset R) = {i,k} ∪ {j,l} := by
    ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
  have h₂ : ({i,j} ∪ {k,l} : Finset R) = {i,l} ∪ {j,k} := by
    ext; simp only [mem_union,mem_insert,mem_singleton]; tauto
  refine Lies.add (Lies.add (((lies_metric i j).mul (lies_metric k l)).smul _) ?_) ?_
  · rw [h₁]; exact ((lies_metric _ _).mul (lies_metric _ _)).smul _
  rw [h₂]; exact ((lies_metric _ _).mul (lies_metric _ _)).smul _

theorem joined_sq (h : apart i j k l) (a b c : ℤ) :
    total (joined i j k l a b c)^2 = 3 * (quad a b c : ℝ) := by
  rw [(joined_lies i j k l a b c).total,amp_sq_eq,joined_form h]
  norm_num

end Bilayer.Triplet.Cluster.Diagram.Overlap
